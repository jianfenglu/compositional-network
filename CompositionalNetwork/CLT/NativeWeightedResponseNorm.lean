import CompositionalNetwork.CLT.WeightedPhysicalResponseReadout

/-! A uniform bound for the complete unweighted canonical response in C.10. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory
open scoped ENNReal
variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable {T : ℝ} {ρ : Measure (X × Z)} {φ : Z → Θ → Z}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
namespace PhysicalResponseModel
variable (m : PhysicalResponseModel T ρ φ μ₀ μ z p)

set_option maxHeartbeats 1000000 in
set_option maxSynthPendingDepth 3 in
omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X]
  [BorelSpace Z] [SecondCountableTopology Z] in
/-- A single constant bounds every canonical parameter eval, with no
dependence on physical time, depth, or label. -/
theorem norm_weightedParameterResponseEval_le
    (hT : 0 ≤ T) (t : Icc (0:ℝ) T) (s : Depth) (a : Θ) :
    ‖m.weightedParameterResponseEval hT t s a‖ ≤ ‖m.point.profile hT‖*‖m.coeff.solve hT‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [weightedParameterResponseEval_apply]
  let Y := m.coeff.solve hT w
  let q := m.responseRepresentative hT w
  change ‖q t (s,a)‖ ≤ _
  calc
    _ ≤ ‖q t‖ := BoundedContinuousFunction.norm_coe_le_norm _ _
    _ ≤ ‖q‖ := ContinuousMap.norm_coe_le_norm _ _
    _ ≤ ‖m.point.profile hT‖*‖Y.1‖ := (m.point.profile hT).le_opNorm _
    _ ≤ ‖m.point.profile hT‖*‖Y‖ :=
      mul_le_mul_of_nonneg_left (norm_fst_le _) (norm_nonneg _)
    _ ≤ ‖m.point.profile hT‖*(‖m.coeff.solve hT‖*‖w‖) :=
      mul_le_mul_of_nonneg_left ((m.coeff.solve hT).le_opNorm _) (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

end PhysicalResponseModel
end CompositionalNetwork.CLT
