module

public import CompositionalNetwork.Continuum
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section

/-!
# Propagating the same-path depth moment

The two coordinates use the same random path, not independent labels.
A uniform Lipschitz estimate on the actual coordinate velocity transports
the initial square moment (11) and gives (19), conditional on the
given characteristic evolution and its pushforward law.
-/

namespace CompositionalNetwork

open Set MeasureTheory Filter
open scoped ENNReal Topology

variable {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

private theorem gronwallBound_mul_error_le {δ C b t : ℝ}
    (hb : 0 ≤ b) :
    gronwallBound δ C (C * b) t ≤ (δ + b) * Real.exp (C * t) := by
  by_cases hn : C = 0
  · simpa [hn, gronwallBound_K0] using le_add_of_nonneg_right (a := δ) hb
  · rw [gronwallBound_of_K_ne_0 hn, mul_comm C b, mul_div_cancel_right₀ b hn]
    nlinarith [Real.exp_pos (C * t)]

/-- The pathwise comparison for coordinates at depths r,s, allowing
arbitrary distinct starting values. Constants are uniform over [0,T]. -/
theorem norm_characteristic_sub_le
    {v : ℝ → Depth → Θ → Θ} {f g : ℝ → Θ} {C T : ℝ} (hC : 0 ≤ C)
    (hv : ∀ t ∈ Icc (0 : ℝ) T, ∀ r s : Depth, ∀ x y : Θ,
      ‖v t r x - v t s y‖ ≤ C * ‖x - y‖ + C * |(r : ℝ) - (s : ℝ)|)
    (r s : Depth)
    (hf : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt f (v t r (f t)) (Icc 0 T) t)
    (hg : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt g (v t s (g t)) (Icc 0 T) t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    ‖f t - g t‖ ≤ (‖f 0 - g 0‖ + |(r : ℝ) - (s : ℝ)|) * Real.exp (C * T) := by
  let w : ℝ → Θ := fun u => f u - g u
  let w' : ℝ → Θ := fun u => v u r (f u) - v u s (g u)
  have hd (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) :
      HasDerivWithinAt w (w' u) (Icc 0 T) u := (hf u hu).sub (hg u hu)
  have hc : ContinuousOn w (Icc (0 : ℝ) T) := fun u hu => (hd u hu).continuousWithinAt
  have hr (u : ℝ) (hu : u ∈ Ico (0 : ℝ) T) : HasDerivWithinAt w (w' u) (Ici u) u :=
    (hd u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu)
  refine (norm_le_gronwallBound_of_norm_deriv_right_le hc hr (le_refl ‖w 0‖)
    (fun u hu => hv u (Ico_subset_Icc_self hu) r s (f u) (g u)) t ht).trans ?_
  exact (gronwallBound_mul_error_le (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by simpa using ht.2) hC))
      (add_nonneg (norm_nonneg _) (abs_nonneg _)))

variable {Ω : Type*} [MeasurableSpace Ω]
variable {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- Equation (19) for the literal coordinate-characteristic law.
The bound is a finite extended-integral bound, not a potentially
vacuous Bochner square integral. -/
theorem pathLaw_depthMoment_of_characteristics
    (θ : ℝ → Ω → ParameterPath Θ) (μ₀ : Measure (ParameterPath Θ))
    (hLaw₀ : μ₀ = ν.map (θ 0)) (hMoment : InitialPathMoment μ₀)
    {v : ℝ → Depth → Θ → Θ} {C T : ℝ} (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hv : ∀ t ∈ Icc (0 : ℝ) T, ∀ r s : Depth, ∀ x y : Θ,
      ‖v t r x - v t s y‖ ≤ C * ‖x - y‖ + C * |(r : ℝ) - (s : ℝ)|)
    (hMeas : ∀ t ∈ Icc (0 : ℝ) T, Measurable (θ t))
    (hEq : ∀ᵐ ω ∂ν, ∀ (s : Depth) (t : ℝ), t ∈ Icc (0 : ℝ) T →
      HasDerivWithinAt (fun u => θ u ω s) (v t s (θ t ω s)) (Icc 0 T) t) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : ℝ) (_ : t ∈ Icc (0 : ℝ) T) (r s : Depth),
      (∫⁻ γ, ENNReal.ofReal (‖γ r - γ s‖ ^ 2) ∂(ν.map (θ t))) ≤
        ENNReal.ofReal (M * |(r : ℝ) - (s : ℝ)| ^ 2) := by
  obtain ⟨M₀, hM₀, hInc₀⟩ := hMoment.increments
  let A : ℝ := 2 * Real.exp (C * T) ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A * (M₀ + 1), by positivity, ?_⟩
  intro t ht r s
  let d : ℝ := |(r : ℝ) - (s : ℝ)|
  let Q (γ : ParameterPath Θ) : ℝ≥0∞ := ENNReal.ofReal (‖γ r - γ s‖ ^ 2)
  have hQ : Measurable Q := by
    have hh : Continuous (fun γ : ParameterPath Θ => ‖γ r - γ s‖ ^ 2) :=
      ((continuous_eval_const r).sub (continuous_eval_const s)).norm.pow 2
    exact hh.measurable.ennreal_ofReal
  have h0m : Measurable (θ 0) := hMeas 0 ⟨le_rfl, hT⟩
  have h0 : (∫⁻ ω, Q (θ 0 ω) ∂ν) ≤ ENNReal.ofReal (M₀ * d ^ 2) := by
    rw [← lintegral_map hQ h0m, ← hLaw₀]
    exact hInc₀ r s
  change (∫⁻ γ, Q γ ∂(ν.map (θ t))) ≤ _
  rw [lintegral_map hQ (hMeas t ht)]
  have hPoint : ∀ᵐ ω ∂ν, Q (θ t ω) ≤
      ENNReal.ofReal A * (Q (θ 0 ω) + ENNReal.ofReal (d ^ 2)) := by
    filter_upwards [hEq] with ω hω
    have hl := norm_characteristic_sub_le hC hv r s (hω r) (hω s) t ht
    have hq := pow_le_pow_left₀ (norm_nonneg _) hl 2
    have H : ‖θ t ω r - θ t ω s‖ ^ 2 ≤ A * (‖θ 0 ω r - θ 0 ω s‖ ^ 2 + d ^ 2) := by
      refine hq.trans ?_
      rw [mul_pow]
      have hsquared : (‖θ 0 ω r - θ 0 ω s‖ + d) ^ 2 ≤
          2 * (‖θ 0 ω r - θ 0 ω s‖ ^ 2 + d ^ 2) := by
        nlinarith [sq_nonneg (‖θ 0 ω r - θ 0 ω s‖ - d)]
      exact (mul_le_mul_of_nonneg_right hsquared (sq_nonneg (Real.exp (C * T)))).trans_eq (by
        unfold A
        ring)
    have HH := ENNReal.ofReal_le_ofReal H
    rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at HH
    exact HH
  have hadd := lintegral_add_right (f := fun ω => Q (θ 0 ω)) (μ := ν)
    (measurable_const : Measurable (fun _ : Ω => ENNReal.ofReal (d ^ 2)))
  have hConst : (∫⁻ _ : Ω, ENNReal.ofReal (d ^ 2) ∂ν) = ENNReal.ofReal (d ^ 2) := by simp
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal A * (Q (θ 0 ω) + ENNReal.ofReal (d ^ 2)) ∂ν :=
      lintegral_mono_ae hPoint
    _ = ENNReal.ofReal A * ((∫⁻ ω, Q (θ 0 ω) ∂ν) + ENNReal.ofReal (d ^ 2)) := by
      have hF : Measurable (fun ω => Q (θ 0 ω) + ENNReal.ofReal (d ^ 2)) :=
        (hQ.comp h0m).add measurable_const
      rw [lintegral_const_mul (ENNReal.ofReal A) hF, hadd, hConst]
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal (M₀ * d ^ 2) + ENNReal.ofReal (d ^ 2)) :=
      by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (sq_nonneg _), ← ENNReal.ofReal_mul hA]
      congr 1
      ring

end CompositionalNetwork
