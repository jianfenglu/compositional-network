module

public import CompositionalNetwork.ContinuumAssembly
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section

/-! # Narrow continuity of the literal continuum law -/

namespace CompositionalNetwork

open MeasureTheory Set Filter
open scoped BoundedContinuousFunction

variable {X Z Θ : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
variable {T : ℝ} {ρ : Measure (X × Z)} {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
variable {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
variable {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
variable {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}

omit [IsProbabilityMeasure μ₀] in
/-- Each actual time map is continuous in its original path label. -/
theorem FiniteContinuumPathLawSolution.continuous_label
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (t : Icc (0 : ℝ) T) : Continuous (Ψ t) :=
  h.continuousPath.comp (continuous_const.prodMk continuous_id)

/-- The actual pushforward is a probability at each physical time. -/
theorem FiniteContinuumPathLawSolution.isProbabilityMeasure
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (t : Icc (0 : ℝ) T) : IsProbabilityMeasure (μ t) := by
  rw [h.law t t.property]
  exact Measure.isProbabilityMeasure_map (h.continuous_label t).measurable.aemeasurable

/-- Narrow continuity tested against every real bounded continuous
function. Only boundedness of the test, not any parameter moment,
is needed in this proof. -/
theorem FiniteContinuumPathLawSolution.continuous_bounded_test
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (f : ParameterPath Θ →ᵇ ℝ) :
    Continuous (fun t : Icc (0 : ℝ) T => ∫ γ, f γ ∂(μ t)) := by
  have hEq (t : Icc (0 : ℝ) T) : (∫ γ, f γ ∂(μ t)) = ∫ γ, f (Ψ t γ) ∂μ₀ := by
    rw [h.law t t.property]
    exact integral_map (h.continuous_label t).measurable.aemeasurable f.continuous.aestronglyMeasurable
  simp only [hEq]
  apply continuous_of_dominated (bound := fun _ => ‖f‖)
  · exact fun t => (f.continuous.comp (h.continuous_label t)).aestronglyMeasurable
  · exact fun t => Eventually.of_forall (fun γ => f.norm_coe_le_norm (Ψ t γ))
  · exact integrable_const _
  · exact Eventually.of_forall (fun γ => f.continuous.comp
      (h.continuousPath.comp (continuous_id.prodMk continuous_const)))

end CompositionalNetwork
