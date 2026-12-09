module

public import CompositionalNetwork.ContinuumDepthQuantitative
public import CompositionalNetwork.ContinuumMomentLaw

@[expose] public section

/-! # Actual finite-horizon path depth moment (19) -/

namespace CompositionalNetwork
open MeasureTheory Set Filter
open scoped ENNReal NNReal

variable {X Z Θ : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
variable [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
variable [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

/-- Equation (19) for the actual finite-horizon law, with uniform
constant in both depths and time. It uses the actual initial
same-path moment (11). The velocity Lipschitz estimate is derived,
not hypothesized. -/
theorem FiniteContinuumPathLawSolution.depthMoment_of_regularResidual
    {T : ℝ} (hT : 0 ≤ T)
    {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (hMom : InitialPathMoment μ₀) (K : ℝ≥0) (hReg : ContinuumResidualRegularity φ K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : ℝ) (_ : t ∈ Icc (0 : ℝ) T) (r s : Depth),
      (∫⁻ γ, ENNReal.ofReal (‖γ r - γ s‖ ^ 2) ∂(μ t)) ≤
        ENNReal.ofReal (M * |(r : ℝ) - (s : ℝ)| ^ 2) := by
  obtain ⟨C, hC, hv⟩ := h.depthVelocity_Lipschitz hρ K hReg
  have h0 : μ₀ = μ₀.map (Ψ 0) := by
    rw [← h.law 0 ⟨le_rfl, hT⟩, h.initialLaw]
  have hMeas (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : Measurable (Ψ t) :=
    (h.continuous_label ⟨t, ht⟩).measurable
  have hEq : ∀ᵐ γ ∂μ₀, ∀ (s : Depth) (t : ℝ), t ∈ Icc (0 : ℝ) T →
      HasDerivWithinAt (fun u => Ψ u γ s)
        (continuumCoordinateVelocity ρ φ (z t) (p t) s (Ψ t γ s)) (Icc 0 T) t := by
    exact Eventually.of_forall fun γ s t ht =>
      let ev : ParameterPath Θ →L[ℝ] Θ := ContinuousMap.evalCLM ℝ s
      ev.hasFDerivAt.comp_hasDerivWithinAt t (h.characteristic t ht γ)
  obtain ⟨M, hM, hBound⟩ := pathLaw_depthMoment_of_characteristics Ψ μ₀ h0 hMom hC hT hv hMeas hEq
  exact ⟨M, hM, fun t ht r s => (h.law t ht).symm ▸ hBound t ht r s⟩

end CompositionalNetwork
