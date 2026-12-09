import CompositionalNetwork.CLT.ContinuumProfiles

/-! Exact profile secants for the joint regularity estimate (166)-(167). -/
namespace CompositionalNetwork
open MeasureTheory Set Filter
open scoped NNReal

variable {A E Θ : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

omit [NormedSpace ℝ E] [NormedSpace ℝ Θ] in
/-- The two separately Lipschitz inputs are compared without changing
both arguments in a single derivative. -/
theorem norm_two_input_sub_le_of_lipschitz
    {Z : Type*} [NormedAddCommGroup Z] {K : ℝ≥0} {f : Z → Θ → E}
    (hz : ∀ a, LipschitzWith K (fun v => f v a))
    (ha : ∀ v, LipschitzWith K (f v)) (v v' : Z) (a a' : Θ) :
    ‖f v a - f v' a'‖ ≤ (K : ℝ) * (‖v - v'‖ + ‖a - a'‖) := by
  have h₁ := (hz a).norm_sub_le v v'
  have h₂ := (ha v').norm_sub_le a a'
  calc
    _ ≤ ‖f v a - f v' a‖ + ‖f v' a - f v' a'‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := (add_le_add h₁ h₂).trans_eq (mul_add _ _ _).symm

omit [NormedSpace ℝ Θ] in
/-- Average the coupled label distances on their original common law.
This is the quantitative content of the W₂ comparison in (165) but
works directly from the shared path, so it does not require a W₂ API. -/
theorem norm_integral_two_input_sub_le
    [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
    {Z : Type*} [NormedAddCommGroup Z] [CompleteSpace E] {K : ℝ≥0}
    {f : Z → Θ → E} (hz : ∀ a, LipschitzWith K (fun v => f v a))
    (ha : ∀ v, LipschitzWith K (f v)) (v v' : Z) (a a' : A → Θ)
    (hI : Integrable (fun ω => f v (a ω)) ν) (hI' : Integrable (fun ω => f v' (a' ω)) ν)
    (hD : Integrable (fun ω => ‖a ω - a' ω‖) ν) :
    ‖(∫ ω, f v (a ω) ∂ν) - (∫ ω, f v' (a' ω) ∂ν)‖ ≤
      (K : ℝ) * (‖v - v'‖ + ∫ ω, ‖a ω - a' ω‖ ∂ν) := by
  rw [← integral_sub hI hI']
  have hB : Integrable (fun ω => (K : ℝ) * (‖v - v'‖ + ‖a ω - a' ω‖)) ν :=
    ((integrable_const _).add hD).const_mul _
  apply (norm_integral_le_of_norm_le hB (Eventually.of_forall fun ω =>
    norm_two_input_sub_le_of_lipschitz hz ha v v' (a ω) (a' ω))).trans
  rw [integral_const_mul, integral_add (integrable_const ‖v - v'‖) hD]
  simp

section Profiles
variable {X Z : Type*}
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
/-- Exact forward secant: one sampled residual secant and one averaged
residual secant. -/
theorem norm_forwardSamplingProfile_sub_le
    {φ : Z → Θ → Z} {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    (μ μ' : Measure (ParameterPath Θ)) (z z' : ℝ → X → Z)
    (G G' : Depth → Θ → Θ) (s r : Depth) (a b : Θ) (x : X) :
    ‖forwardSamplingProfile φ μ z G s a x - forwardSamplingProfile φ μ' z' G' r b x‖ ≤
      (K : ℝ) * (‖z s x - z' r x‖ + ‖G s a - G' r b‖) +
        ‖averagedResidual φ μ s (z s x) - averagedResidual φ μ' r (z' r x)‖ := by
  unfold forwardSamplingProfile
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (add_le_add
    (norm_two_input_sub_le_of_lipschitz hReg.state_lipschitz hReg.parameter_lipschitz _ _ _ _) le_rfl)

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
/-- Exact adjoint secant including the remaining difference of the true
data adjoints. The apparent mixed term is bounded by the fixed original
averaged Jacobian envelope and does not add a random coefficient. -/
theorem norm_adjointSamplingProfile_sub_le
    [CompleteSpace Z]
    {φ : Z → Θ → Z} {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    (μ μ' : Measure (ParameterPath Θ)) (z z' : ℝ → X → Z) (p p' : ℝ → X → Z → Z)
    (G G' : Depth → Θ → Θ) (s r : Depth) (a b : Θ) (xy : X × Z)
    (hA : ‖averagedStateJacobian φ μ' r (z' r xy.1)‖ ≤ (K : ℝ)) :
    ‖adjointSamplingProfile φ μ z p G s a xy - adjointSamplingProfile φ μ' z' p' G' r b xy‖ ≤
      ((K : ℝ) * (‖z s xy.1 - z' r xy.1‖ + ‖G s a - G' r b‖) +
        ‖averagedStateJacobian φ μ s (z s xy.1) - averagedStateJacobian φ μ' r (z' r xy.1)‖) *
        ‖p s xy.1 xy.2‖ + 2 * (K : ℝ) * ‖p s xy.1 xy.2 - p' r xy.1 xy.2‖ := by
  let J := continuumStatePartial φ (z s xy.1) (G s a)
  let J' := continuumStatePartial φ (z' r xy.1) (G' r b)
  let A := averagedStateJacobian φ μ s (z s xy.1)
  let A' := averagedStateJacobian φ μ' r (z' r xy.1)
  let u := p s xy.1 xy.2
  let u' := p' r xy.1 xy.2
  change ‖(J-A).adjoint u - (J'-A').adjoint u'‖ ≤ _
  have hDiff : (J-A).adjoint u - (J'-A').adjoint u' =
      ((J-A)-(J'-A')).adjoint u + (J'-A').adjoint (u-u') := by
    simp only [map_sub, ContinuousLinearMap.sub_apply]
    abel
  have hJ : ‖(J-A)-(J'-A')‖ ≤
      (K : ℝ) * (‖z s xy.1 - z' r xy.1‖ + ‖G s a - G' r b‖) + ‖A-A'‖ := by
    rw [sub_sub_sub_comm]
    apply (norm_sub_le _ _).trans
    exact add_le_add (norm_two_input_sub_le_of_lipschitz hReg.statePartial_state_lipschitz
      hReg.statePartial_parameter_lipschitz _ _ _ _) le_rfl
  have hJ' : ‖J'-A'‖ ≤ 2 * (K : ℝ) :=
    (norm_sub_le _ _).trans ((add_le_add (hReg.state_bound _ _) hA).trans_eq (by ring))
  rw [hDiff]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (ContinuousLinearMap.le_opNorm _ _).trans
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul_of_nonneg_right hJ (norm_nonneg _)
  · apply (ContinuousLinearMap.le_opNorm _ _).trans
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul_of_nonneg_right hJ' (norm_nonneg _)

end Profiles
end CompositionalNetwork
