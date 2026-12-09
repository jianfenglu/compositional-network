import CompositionalNetwork.ContinuumMomentLaw
import Mathlib.MeasureTheory.Function.L2Space

/-! The same initial path controls the common-path L² depth modulus in C.2. -/
namespace CompositionalNetwork
open MeasureTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace

variable {Θ H : Type*} [NormedAddCommGroup Θ]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Lift a bounded sampling profile with the manuscript's depth/label
Lipschitz bound to continuous Bochner L² under the common initial path
of (11). No independent depth coupling is used. -/
theorem continuous_commonPath_samplingProfile_Lp_of_lipschitz
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (hMoment : InitialPathMoment μ₀)
    (F : Depth → Θ → H)
    (hLp : ∀ s : Depth, MemLp (fun γ : ParameterPath Θ => F s (γ s)) 2 μ₀)
    {C : ℝ}
    (hLip : ∀ r s a b,
      ‖F r a - F s b‖ ≤ C * (|(r : ℝ) - (s : ℝ)| + dist a b)) :
    Continuous (fun s : Depth => (hLp s).toLp (fun γ : ParameterPath Θ => F s (γ s))) := by
  obtain ⟨B, hB, hBM⟩ := hMoment.increments
  let U (s : Depth) := (hLp s).toLp (fun γ : ParameterPath Θ => F s (γ s))
  let K : ℝ := Real.sqrt (2 * C^2 * (1+B))
  let D : ℝ≥0 := Real.toNNReal K
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hKsq : K^2 = 2 * C^2 * (1+B) := Real.sq_sqrt (by positivity)
  change Continuous U
  apply LipschitzWith.continuous (K := D)
  apply LipschitzWith.of_dist_le_mul
  intro r s
  let δ : ℝ := |(r : ℝ) - (s : ℝ)|
  have hδ : 0 ≤ δ := abs_nonneg _
  obtain ⟨_, hdI, hdSq⟩ := depthMoment_bochner_of_lintegral r s hB (hBM r s)
  have hd' (γ : ParameterPath Θ) :
      ‖F r (γ r) - F s (γ s)‖ ^ 2 ≤ 2 * C^2 * (δ^2 + dist (γ r) (γ s)^2) := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (hLip r s (γ r) (γ s)) 2).trans
    rw [mul_pow]
    calc
      _ ≤ C^2 * (2 * (δ^2 + dist (γ r) (γ s)^2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (δ - dist (γ r) (γ s))]) (sq_nonneg C)
      _ = _ := by ring
  have hSq : ‖U r - U s‖ ^ 2 =
      ∫ γ, ‖F r (γ r) - F s (γ s)‖ ^ 2 ∂μ₀ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (U r) (U s), (hLp r).coeFn_toLp, (hLp s).coeFn_toLp]
      with γ hSub hr hs
    have hr' : U r γ = F r (γ r) := hr
    have hs' : U s γ = F s (γ s) := hs
    rw [real_inner_self_eq_norm_sq, hSub, Pi.sub_apply, hr', hs']
  have hI : Integrable (fun γ : ParameterPath Θ => δ^2 + dist (γ r) (γ s)^2) μ₀ :=
    (integrable_const _).add hdI
  have hh : (∫ γ, ‖F r (γ r) - F s (γ s)‖ ^ 2 ∂μ₀) ≤ (K * δ)^2 := by
    apply (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (hI.const_mul (2*C^2)) (Eventually.of_forall hd')).trans
    rw [integral_const_mul, integral_add (integrable_const (δ^2)) hdI]
    have hdM : (∫ γ : ParameterPath Θ, dist (γ r) (γ s)^2 ∂μ₀) ≤ B * δ^2 := by
      simpa only [δ, mul_pow, Real.sq_sqrt hB] using hdSq
    simp only [integral_const, probReal_univ, one_smul]
    calc
      _ ≤ (2*C^2) * (δ^2 + B * δ^2) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hdM) (by positivity)
      _ = (K*δ)^2 := by rw [mul_pow, hKsq]; ring
  rw [dist_eq_norm, Real.coe_toNNReal _ hK]
  change ‖U r - U s‖ ≤ K * δ
  exact le_of_sq_le_sq (hSq.trans_le hh) (mul_nonneg hK hδ)

end CompositionalNetwork
