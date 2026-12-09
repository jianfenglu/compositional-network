import CompositionalNetwork.CLT.NativeWeightedStateReadouts
import CompositionalNetwork.CLT.WeightedLpTemporalEstimate

/-! The (G,A) time difference tested on the true forward path
and with no boundedness assumption on individual L² data values. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter
open PhysicalResponseModel
open scoped NNReal ENNReal

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] {φ : Z → Θ → Z}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}

set_option maxSynthPendingDepth 3 in
omit [NormedAddCommGroup X] [BorelSpace X] [SecondCountableTopology X]
  [BorelSpace Z] [SecondCountableTopology Z] [IsProbabilityMeasure ρ] in
theorem nativeWeightedForwardA_time_sub_le
    {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    (m : PhysicalResponseModel T ρ φ μ₀ μ z p)
    (hT : 0 ≤ T) (t u : Icc (0:ℝ) T) (s r : Depth)
    {B : ℝ} (S : m.NativeWeightedStateReadouts hT t s r B)
    (S' : m.NativeWeightedStateReadouts hT u s r B)
    {CZ CG : ℝ} (hCZ : 0 ≤ CZ) (hCG : 0 ≤ CG)
    (hz : ∀ᵐ x ∂ρ.map Prod.fst, ‖z t s x-z u s x‖ ≤ CZ* |(t:ℝ)-(u:ℝ)|)
    (hG : ∀ a, ‖m.G t s a-m.G u s a‖ ≤ CG* |(t:ℝ)-(u:ℝ)|)
    (a : Θ) (w : PhysicalForcing T ρ) :
    ‖S.forwardA a w-S'.forwardA a w‖ ≤
      (K:ℝ)*‖m.weightedForwardResponseEval hT t s w-m.weightedForwardResponseEval hT u s w‖+
      (K:ℝ)*(CZ+CG)* |(t:ℝ)-(u:ℝ)| *‖m.weightedForwardResponseEval hT u s w‖ := by
  let g := m.weightedForwardResponseEval hT t s w
  let g' := m.weightedForwardResponseEval hT u s w
  apply norm_lp_le_two_weighted_norms _ (g-g') g' K.coe_nonneg
    (by positivity : 0 ≤ (K:ℝ)*(CZ+CG)*|(t:ℝ)-(u:ℝ)|)
  filter_upwards [hz,S.forward_ae a w,S'.forward_ae a w,Lp.coeFn_sub (S.forwardA a w) (S'.forwardA a w),
    Lp.coeFn_sub g g'] with x hx ht hu hs hg
  simp only [hs,hg,Pi.sub_apply,ht,hu]
  let J := continuumStatePartial φ (z t s x) (m.G t s a)
  let J' := continuumStatePartial φ (z u s x) (m.G u s a)
  let J₀ := continuumStatePartial φ (z u s x) (m.G t s a)
  have h1 : ‖J-J'‖ ≤ (K:ℝ)*(CZ+CG)* |(t:ℝ)-(u:ℝ)| := by
    have h2 := (hReg.statePartial_state_lipschitz (m.G t s a)).norm_sub_le (z t s x) (z u s x)
    have h3 := (hReg.statePartial_parameter_lipschitz (z u s x)).norm_sub_le (m.G t s a) (m.G u s a)
    calc
      _ ≤ ‖J-J₀‖+‖J₀-J'‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (K:ℝ)*‖z t s x-z u s x‖+(K:ℝ)*‖m.G t s a-m.G u s a‖ := add_le_add h2 h3
      _ ≤ (K:ℝ)*(CZ* |(t:ℝ)-(u:ℝ)|)+(K:ℝ)*(CG* |(t:ℝ)-(u:ℝ)|) :=
        add_le_add (mul_le_mul_of_nonneg_left hx K.coe_nonneg)
          (mul_le_mul_of_nonneg_left (hG a) K.coe_nonneg)
      _ = _ := by ring
  change ‖J (g x)-J' (g' x)‖ ≤ _
  apply (norm_sub_le_norm_sub_add_norm_sub _ (J (g' x)) _).trans
  rw [← map_sub,← ContinuousLinearMap.sub_apply]
  exact add_le_add (((J.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hReg.state_bound _ _) (norm_nonneg _))))
    (((J-J').le_opNorm _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)))

end CompositionalNetwork.CLT
