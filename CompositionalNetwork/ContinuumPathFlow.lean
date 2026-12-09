module

public import CompositionalNetwork.ContinuumCharacteristic
public import Mathlib.Topology.CompactOpen

@[expose] public section

/-!
# Lifting the prescribed coordinate velocity to actual continuous paths

The field acts on (C([0,1],\Theta)) with its supremum norm. We solve its
Banach-space ODE directly: the characteristic is differentiable in path
norm, not merely at each depth, and its initial-label map is continuous.
Self-consistency over the unknown law is a separate problem.
-/

namespace CompositionalNetwork

open Set Metric
open scoped NNReal

variable {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [CompleteSpace Θ]

/-- Existence of a prescribed-velocity path flow, retaining the literal
coordinatewise drift in the supremum-norm derivative. The output map is
Lipschitz jointly in the finite time and initial path. -/
theorem exists_pathCharacteristic
    (v : ℝ → Depth → Θ → Θ) {C B T : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hSpace : ∀ t ∈ Icc (0 : ℝ) T, ∀ s a b, ‖v t s a - v t s b‖ ≤ C * ‖a - b‖)
    (hBound : ∀ t ∈ Icc (0 : ℝ) T, ∀ s a, ‖v t s a‖ ≤ B)
    (hCont : Continuous (fun x : Icc (0 : ℝ) T × Depth × Θ => v x.1 x.2.1 x.2.2)) :
    ∃ (F : ℝ → ParameterPath Θ → ParameterPath Θ)
      (Ψ : ℝ → ParameterPath Θ → ParameterPath Θ),
      (∀ t ∈ Icc (0 : ℝ) T, ∀ γ s, F t γ s = v t s (γ s)) ∧
      (∀ γ, Ψ 0 γ = γ) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ γ, HasDerivWithinAt (fun u => Ψ u γ)
        (F t (Ψ t γ)) (Icc 0 T) t) ∧
      LipschitzWith ⟨B + Real.exp (C * T), by positivity⟩
        (fun x : Icc (0 : ℝ) T × ParameterPath Θ => Ψ x.1 x.2) := by
  let clamp (t : ℝ) : Icc (0 : ℝ) T :=
    ⟨max 0 (min T t), le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hcClamp : Continuous clamp :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  have hClamp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : (clamp t : ℝ) = t :=
    (max_eq_right (le_min hT ht.1)).trans (min_eq_right ht.2)
  let F (t : ℝ) (γ : ParameterPath Θ) : ParameterPath Θ :=
    ⟨fun s => v (clamp t) s (γ s),
      hCont.comp (continuous_const.prodMk (continuous_id.prodMk γ.continuous))⟩
  have hEval (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (γ : ParameterPath Θ) (s : Depth) :
      F t γ s = v t s (γ s) := by
    change v (clamp t) s (γ s) = _
    rw [hClamp t ht]
  let K : ℝ≥0 := ⟨C, hC⟩
  have hFspace (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : LipschitzWith K (F t) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simp only [dist_eq_norm]
    apply (ContinuousMap.norm_le _ (mul_nonneg hC (norm_nonneg (a - b)))).mpr
    intro s
    change ‖F t a s - F t b s‖ ≤ C * ‖a - b‖
    rw [hEval t ht, hEval t ht]
    exact (hSpace t ht s _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (a - b) s) hC)
  have hFbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (γ : ParameterPath Θ) : ‖F t γ‖ ≤ B := by
    apply (ContinuousMap.norm_le _ hB).mpr
    intro s
    rw [hEval t ht]
    exact hBound t ht s (γ s)
  have hFtime (γ : ParameterPath Θ) : Continuous (fun t => F t γ) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hCont.comp ((hcClamp.comp continuous_fst).prodMk
      (continuous_snd.prodMk (γ.continuous.comp continuous_snd)))
  let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
  let R : ℝ≥0 := ⟨B * T + 1, by positivity⟩
  let M : ℝ≥0 := ⟨B, hB⟩
  have hEx (γ : ParameterPath Θ) :
      ∃ g : ℝ → ParameterPath Θ, g 0 = γ ∧ ∀ t ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt g (F t (g t)) (Icc 0 T) t := by
    have hPicard : IsPicardLindelof F t₀ γ R 0 M K := by
      constructor
      · exact fun t ht => (hFspace t ht).lipschitzOnWith
      · exact fun x _ => (hFtime x).continuousOn
      · exact fun t ht x _ => hFbound t ht x
      · change B * max (T - 0) (0 - 0) ≤ B * T + 1 - 0
        simp [hT]
    exact hPicard.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose g hg using hEx
  let Ψ (t : ℝ) (γ : ParameterPath Θ) := g γ t
  have h0 (γ : ParameterPath Θ) : Ψ 0 γ = γ := (hg γ).1
  have hD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (γ : ParameterPath Θ) :
      HasDerivWithinAt (fun u => Ψ u γ) (F t (Ψ t γ)) (Icc 0 T) t := (hg γ).2 t ht
  have hDiff (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (a b : ParameterPath Θ) :
      ‖Ψ t a - Ψ t b‖ ≤ ‖a - b‖ * Real.exp (C * T) := by
    let w (u : ℝ) := Ψ u a - Ψ u b
    let w' (u : ℝ) := F u (Ψ u a) - F u (Ψ u b)
    have hd (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) : HasDerivWithinAt w (w' u) (Icc 0 T) u :=
      (hD u hu a).sub (hD u hu b)
    have hc : ContinuousOn w (Icc (0 : ℝ) T) := fun u hu => (hd u hu).continuousWithinAt
    have hr (u : ℝ) (hu : u ∈ Ico (0 : ℝ) T) : HasDerivWithinAt w (w' u) (Ici u) u :=
      (hd u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu)
    have hW (u : ℝ) (hu : u ∈ Ico (0 : ℝ) T) : ‖w' u‖ ≤ C * ‖w u‖ + 0 := by
      simpa only [add_zero, dist_eq_norm, w, w', K] using
        (hFspace u (Ico_subset_Icc_self hu)).dist_le_mul (Ψ u a) (Ψ u b)
    have hG := norm_le_gronwallBound_of_norm_deriv_right_le hc hr (le_refl ‖w 0‖) hW t ht
    rw [gronwallBound_ε0, sub_zero] at hG
    have h0w : w 0 = a - b := by simp [w, h0]
    rw [h0w] at hG
    exact hG.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht.2 hC)) (norm_nonneg _))
  have hTimeOrdered (t u : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (hu : u ∈ Icc (0 : ℝ) T)
      (hle : t ≤ u) (γ : ParameterPath Θ) : ‖Ψ u γ - Ψ t γ‖ ≤ B * (u - t) := by
    have hsub : Icc t u ⊆ Icc (0 : ℝ) T := fun x hx => ⟨ht.1.trans hx.1, hx.2.trans hu.2⟩
    exact norm_image_sub_le_of_norm_deriv_le_segment'
      (fun x hx => (hD x (hsub hx) γ).mono hsub)
      (fun x hx => hFbound x (hsub (Ico_subset_Icc_self hx)) (Ψ x γ)) u ⟨hle, le_rfl⟩
  have hTime (t u : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (hu : u ∈ Icc (0 : ℝ) T)
      (γ : ParameterPath Θ) : ‖Ψ t γ - Ψ u γ‖ ≤ B * |t - u| := by
    rcases le_total t u with hle | hle
    · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      exact hTimeOrdered t u ht hu hle γ
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hTimeOrdered u t hu ht hle γ
  refine ⟨F, Ψ, hEval, h0, hD, ?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm]
  have ht : |(x.1 : ℝ) - (y.1 : ℝ)| ≤ dist x y := by
    simpa only [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq] using
      (le_max_left (dist x.1 y.1) (dist x.2 y.2))
  have hs : ‖x.2 - y.2‖ ≤ dist x y := by
    rw [← dist_eq_norm, Prod.dist_eq]
    exact le_max_right _ _
  calc
    _ ≤ ‖Ψ x.1 x.2 - Ψ y.1 x.2‖ + ‖Ψ y.1 x.2 - Ψ y.1 y.2‖ := by
      simp only [← dist_eq_norm]
      exact dist_triangle _ _ _
    _ ≤ B * |(x.1 : ℝ) - (y.1 : ℝ)| + ‖x.2 - y.2‖ * Real.exp (C * T) :=
      add_le_add (hTime _ _ x.1.property y.1.property _) (hDiff _ y.1.property _ _)
    _ ≤ B * dist x y + dist x y * Real.exp (C * T) :=
      add_le_add (mul_le_mul_of_nonneg_left ht hB) (mul_le_mul_of_nonneg_right hs (Real.exp_nonneg _))
    _ = _ := by
      change _ = (B + Real.exp (C * T)) * dist x y
      ring

end CompositionalNetwork
