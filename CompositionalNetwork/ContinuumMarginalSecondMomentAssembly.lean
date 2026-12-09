module

public import CompositionalNetwork.ContinuumMarginalSecondMoment
public import CompositionalNetwork.ContinuumTimeEstimatesAssembly

@[expose] public section

/-! # Proposition 2.5 (13) for the actual finite-horizon law -/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace CompositionalNetwork

variable {X Z Θ : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [MeasurableSpace X] [SecondCountableTopology X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
variable [MeasurableSpace Z] [SecondCountableTopology Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
variable [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

/-- Proposition 2.5 (13): one finite bound controls the square integral
of every depth marginal at every time on the actual solution horizon.
The initial law need not have bounded support. -/
theorem FiniteContinuumPathLawSolution.marginalSecondMoment
    {T : ℝ} (hT : 0 ≤ T)
    {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z} {K : ℝ≥0}
    (h : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    (hInitial : InitialPathMoment μ₀)
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (hsol : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ∈ Icc 0 T, ∀ s : Depth,
      (∫⁻ a, ENNReal.ofReal (‖a‖ ^ 2) ∂depthMarginal (μ t) s) ≤ C := by
  obtain ⟨B, _, _, hB, _, _, hCost⟩ := hsol.time_estimates hρ h
  apply depthMarginal_secondMoment_uniform_of_timeCost μ₀ hInitial μ (sq_nonneg (B * T))
  intro t ht s
  obtain ⟨hf, hg⟩ := (hCost t ht 0 ⟨le_rfl, hT⟩).1 s
  rw [hsol.initialLaw] at hf hg
  let C := depthTransportCostSquared (depthMarginal (μ t) s) (depthMarginal μ₀ s)
  change C < ⊤ at hf
  change Real.sqrt C.toReal ≤ B * |t - 0| at hg
  have hBT : B * |t - 0| ≤ B * T := by
    rw [sub_zero, abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left ht.2 hB
  have hr := pow_le_pow_left₀ (Real.sqrt_nonneg C.toReal) (hg.trans hBT) 2
  rw [Real.sq_sqrt ENNReal.toReal_nonneg] at hr
  calc
    C = ENNReal.ofReal C.toReal := (ENNReal.ofReal_toReal hf.ne).symm
    _ ≤ ENNReal.ofReal ((B * T) ^ 2) := ENNReal.ofReal_le_ofReal hr

end CompositionalNetwork
