import CompositionalNetwork.CLT.CoupledResponse

/-! C.11: depth regularity of both state paths in the literal Volterra system.
Importantly, the mixed suffix (B) is charged only after its integral
representation, and (C,D) use a bounded pointwise parameter response. -/
namespace CompositionalNetwork.CLT
open MeasureTheory Set
open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem bounded_continuousDepth_integralDifferences (f : DepthResponse E)
    (B : ℝ) (hf : ∀ q, ‖f q‖ ≤ B)
    (r s : ResponseDepth) (hrs : r ≤ s) :
    (‖(∫ x in (0 : ℝ)..(s : ℝ), f (continuumTimeClamp zero_le_one x)) -
        (∫ x in (0 : ℝ)..(r : ℝ), f (continuumTimeClamp zero_le_one x))‖ ≤
      B * ((s : ℝ)-r)) ∧
    (‖(∫ x in (s : ℝ)..(1 : ℝ), f (continuumTimeClamp zero_le_one x)) -
        (∫ x in (r : ℝ)..(1 : ℝ), f (continuumTimeClamp zero_le_one x))‖ ≤
      B * ((s : ℝ)-r)) := by
  let g : ℝ → E := fun x => f (continuumTimeClamp zero_le_one x)
  have hg : Continuous g := f.continuous.comp (continuous_continuumTimeClamp zero_le_one)
  have hlocal :
      ‖∫ x in (r : ℝ)..(s : ℝ), g x‖ ≤ B * ((s : ℝ)-r) := by
    simpa only [abs_of_nonneg (sub_nonneg.mpr (show (r : ℝ) ≤ (s : ℝ) from hrs))] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (f := g) (a := (r : ℝ)) (b := (s : ℝ)) (C := B) (fun x _ => hf _))
  have hp := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) 0 (r : ℝ)) (hg.intervalIntegrable (r : ℝ) (s : ℝ))
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) (r : ℝ) (s : ℝ)) (hg.intervalIntegrable (s : ℝ) 1)
  constructor
  · change ‖(∫ x in (0 : ℝ)..(s : ℝ), g x) - ∫ x in (0 : ℝ)..(r : ℝ), g x‖ ≤ _
    rw [← hp, add_sub_cancel_left]
    exact hlocal
  · change ‖(∫ x in (s : ℝ)..(1 : ℝ), g x) - ∫ x in (r : ℝ)..(1 : ℝ), g x‖ ≤ _
    rw [norm_sub_rev, ← hs, add_sub_cancel_right]
    exact hlocal

variable {T : ℝ} {Z P Q : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- ResponseDepth slopes of the solved G/H response, based on the literal physical
forward and strict-suffix equations, not on pointwise evaluation of L² labels. -/
theorem coupledStateResponse_depthModulus (c : CoupledResponseCoefficients T Z P Q)
    (hT : 0 ≤ T) (w : ResponsePath T (ResponseStates Z P))
    {Y} (hY : c.IsSolution hT w Y) (t : Icc (0 : ℝ) T)
    (r s : ResponseDepth) (hrs : r ≤ s)
    (WG WH CG DH BG AG AH : ℝ)
    (hWG : ‖(w t).1 s - (w t).1 r‖ ≤ WG*((s : ℝ)-r))
    (hWH : ‖(w t).2 s - (w t).2 r‖ ≤ WH*((s : ℝ)-r))
    (hCG : ‖c.C t (Y.2 t) s - c.C t (Y.2 t) r‖ ≤ CG*((s : ℝ)-r))
    (hDH : ‖c.D t (Y.2 t) s - c.D t (Y.2 t) r‖ ≤ DH*((s : ℝ)-r))
    (hBG : ‖c.B t (Y.1 t).1 s - c.B t (Y.1 t).1 r‖ ≤ BG*((s : ℝ)-r))
    (hAG : ∀ q, ‖c.A t q ((Y.1 t).1 q)‖ ≤ AG)
    (hAH : ∀ q, ‖c.Aadj t q ((Y.1 t).2 q)‖ ≤ AH) :
    (‖(Y.1 t).1 s - (Y.1 t).1 r‖ ≤ (WG+CG+AG)*((s : ℝ)-r)) ∧
    (‖(Y.1 t).2 s - (Y.1 t).2 r‖ ≤ (WH+BG+DH+AH)*((s : ℝ)-r)) := by
  let F : DepthResponse Z := ⟨_, (c.A t).continuous.clm_apply (Y.1 t).1.continuous⟩
  let A : DepthResponse P := ⟨_, (c.Aadj t).continuous.clm_apply (Y.1 t).2.continuous⟩
  let IF : ResponseDepth → Z := fun q =>
    ∫ x in (0 : ℝ)..(q : ℝ), F (continuumTimeClamp zero_le_one x)
  let IA : ResponseDepth → P := fun q =>
    ∫ x in (q : ℝ)..(1 : ℝ), A (continuumTimeClamp zero_le_one x)
  have hIF : ‖IF s-IF r‖ ≤ AG*((s : ℝ)-r) :=
    (bounded_continuousDepth_integralDifferences F AG hAG r s hrs).1
  have hIA : ‖IA s-IA r‖ ≤ AH*((s : ℝ)-r) :=
    (bounded_continuousDepth_integralDifferences A AH hAH r s hrs).2
  have hg (q : ResponseDepth) : (Y.1 t).1 q = (w t).1 q + c.C t (Y.2 t) q + IF q :=
    c.isSolution_forward_apply hT hY t q
  have hh (q : ResponseDepth) : (Y.1 t).2 q = c.J ((Y.1 t).1 responseDepthOne) +
      ((w t).2 responseDepthOne-(w t).2 q) + c.B t (Y.1 t).1 q +
      c.D t (Y.2 t) q + IA q :=
    c.isSolution_adjoint_apply hT hY t q
  have eg : (Y.1 t).1 s - (Y.1 t).1 r =
      ((w t).1 s-(w t).1 r) + (c.C t (Y.2 t) s-c.C t (Y.2 t) r) +
      (IF s-IF r) := by rw [hg s, hg r]; abel
  have eh : (Y.1 t).2 s - (Y.1 t).2 r =
      ((w t).2 r-(w t).2 s) + (c.B t (Y.1 t).1 s-c.B t (Y.1 t).1 r) +
      (c.D t (Y.2 t) s-c.D t (Y.2 t) r) + (IA s-IA r) := by rw [hh s, hh r]; abel
  constructor
  · rw [eg]
    calc
      _ ≤ (‖(w t).1 s-(w t).1 r‖ + ‖c.C t (Y.2 t) s-c.C t (Y.2 t) r‖) +
           ‖IF s-IF r‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by linarith
  · rw [eh]
    have hWH' : ‖(w t).2 r - (w t).2 s‖ ≤ WH*((s : ℝ)-r) := by rwa [norm_sub_rev]
    calc
      _ ≤ ((‖(w t).2 r-(w t).2 s‖ + ‖c.B t (Y.1 t).1 s-c.B t (Y.1 t).1 r‖) +
           ‖c.D t (Y.2 t) s-c.D t (Y.2 t) r‖) + ‖IA s-IA r‖ :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ ≤ _ := by linarith

end CompositionalNetwork.CLT
