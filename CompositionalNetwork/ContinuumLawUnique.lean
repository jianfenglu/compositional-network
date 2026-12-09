module

public import CompositionalNetwork.ContinuumWellPosedness
public import CompositionalNetwork.ContinuumUniqueness

@[expose] public section

/-! # Uniqueness of native finite-horizon characteristic path laws -/

namespace CompositionalNetwork

open Set Filter MeasureTheory
open scoped NNReal

variable {X Z Θ : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
variable [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
variable [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

omit [BorelSpace X] [SecondCountableTopology X] [BorelSpace Z] [SecondCountableTopology Z] in
/-- The exact norm bounds for any finite-horizon solution, by uniqueness of its fixed-law depth profiles. -/
theorem finiteSolution_profile_bounds
    {T : ℝ} {ρ : Measure (X × Z)} {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (K : ℝ≥0) (hReg : ContinuumResidualRegularity φ K)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    (∀ (s : Depth) x, ‖z t s x‖ ≤ ‖V x‖ * Real.exp ((K : ℝ) * s)) ∧
    (∀ (s : Depth) x y, ‖p t s x y‖ ≤ ‖z t 1 x - y‖ * Real.exp ((K : ℝ) * (1 - s))) := by
  letI : IsProbabilityMeasure (μ t) := h.isProbabilityMeasure ⟨t, ht⟩
  have h₁ := hReg.smooth.of_le (show (1 : WithTop ℕ∞) ≤ 2 by decide)
  obtain ⟨q, _, hq, hqU⟩ :=
    fixedProfile_forward_exists_unique φ h₁ (μ t) K hReg.state_bound hReg.zero V
  obtain ⟨a, _, ha, haU⟩ :=
    fixedProfile_adjoint_exists_unique φ h₁ (μ t) K hReg.state_bound (h.forward t ht)
  exact ⟨fun s x => (hqU (z t) (h.forward t ht) s x) ▸ hq s x,
    fun s x y => (haU (p t) (h.adjoint t ht) s x y) ▸ ha s x y⟩

/-- Two genuine finite-horizon characteristic solutions with the same
initial law coincide at every admissible time, both as label maps and
as measures. No differentiability of their discrepancy in sup norm
or comparison with a surrogate sampling law is assumed. -/
theorem finite_continuumPathLaw_unique
    (ρ : Measure (X × Z)) [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {T : ℝ} (hT : 0 ≤ T)
    {μ₁ μ₂ : ℝ → Measure (ParameterPath Θ)}
    {Ψ₁ Ψ₂ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z₁ z₂ : ℝ → ℝ → X → Z} {p₁ p₂ : ℝ → ℝ → X → Z → Z}
    (h₁ : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ₁ Ψ₁ z₁ p₁)
    (h₂ : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ₂ Ψ₂ z₂ p₂)
    (K : ℝ≥0) (hReg : ContinuumResidualRegularity φ K) :
    (∀ t ∈ Icc (0 : ℝ) T, ∀ γ, Ψ₁ t γ = Ψ₂ t γ) ∧ EqOn μ₁ μ₂ (Icc 0 T) := by
  obtain ⟨ME, hEnvelope⟩ := exists_fixedProfile_common_adjoint_envelope ρ hρ V K
  let M : ℝ := ME
  let Cq := (K : ℝ) * Real.exp (K + 1)
  let Cp := (Cq + (K : ℝ) * (Cq + 1) * M) * Real.exp (K + 1)
  let B := (K : ℝ) * M
  let L := (K : ℝ) * (Cp + Cq * M)
  have hM : 0 ≤ M := ME.coe_nonneg
  have hB : 0 ≤ B := mul_nonneg K.coe_nonneg hM
  have hL : 0 ≤ L := by dsimp [L, Cp, Cq]; positivity
  have hControl {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
      {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
      (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) := by
    letI : IsProbabilityMeasure (μ t) := h.isProbabilityMeasure ⟨t, ht⟩
    obtain ⟨hZ, hP⟩ := finiteSolution_profile_bounds h K hReg t ht
    exact continuumVelocity_profile_controls (ρ := ρ) (μ t) φ K hReg.state_lipschitz
      hReg.parameter_lipschitz hReg.zero hReg.statePartial_state_lipschitz
      hReg.statePartial_parameter_lipschitz hReg.state_bound hReg.parameterPartial_continuous
      hReg.parameter_bound hReg.norm_parameterPartial_sub_le
      (h.forward t ht) (h.adjoint t ht) hP (hEnvelope _ _ hZ hP)
  apply finiteContinuumPathLawSolution_eq_of_velocity_comparison h₁ h₂ hT hB (add_nonneg hB hL)
    (fun t ht => (hControl h₁ t ht).2.2.1) (fun t ht => (hControl h₂ t ht).2.2.1)
  intro t ht δ hδ hLabels s a b
  have hδp (r : Depth) : ∀ᵐ γ ∂μ₀, ‖Ψ₁ t γ r - Ψ₂ t γ r‖ ≤ δ :=
    Eventually.of_forall fun γ =>
      (ContinuousMap.norm_coe_le_norm (Ψ₁ t γ - Ψ₂ t γ) r).trans (hLabels γ)
  obtain ⟨hZ₁, hP₁⟩ := finiteSolution_profile_bounds h₁ K hReg t ht
  obtain ⟨hZ₂, hP₂⟩ := finiteSolution_profile_bounds h₂ K hReg t ht
  have hSame : ‖continuumCoordinateVelocity ρ φ (z₁ t) (p₁ t) s b -
      continuumCoordinateVelocity ρ φ (z₂ t) (p₂ t) s b‖ ≤ L * δ := by
    exact continuumCoordinateVelocity_coupled_stability ρ μ₀ (Ψ₁ t) (Ψ₂ t)
      (h₁.continuous_label ⟨t, ht⟩).measurable (h₂.continuous_label ⟨t, ht⟩).measurable
      K hReg.state_lipschitz hReg.parameter_lipschitz hReg.zero
      hReg.statePartial_state_lipschitz hReg.statePartial_parameter_lipschitz hReg.state_bound
      hReg.parameterPartial_state_lipschitz hReg.parameter_bound hδ hM hδp
      ((h₁.law t ht) ▸ h₁.forward t ht) ((h₂.law t ht) ▸ h₂.forward t ht)
      ((h₁.law t ht) ▸ h₁.adjoint t ht) ((h₂.law t ht) ▸ h₂.adjoint t ht)
      hP₁ hP₂ (hEnvelope _ _ hZ₁ hP₁) (hEnvelope _ _ hZ₂ hP₂) s b
  calc
    _ ≤ ‖continuumCoordinateVelocity ρ φ (z₁ t) (p₁ t) s a -
        continuumCoordinateVelocity ρ φ (z₁ t) (p₁ t) s b‖ +
        ‖continuumCoordinateVelocity ρ φ (z₁ t) (p₁ t) s b -
        continuumCoordinateVelocity ρ φ (z₂ t) (p₂ t) s b‖ := by
      simp only [← dist_eq_norm]
      exact dist_triangle _ _ _
    _ ≤ B * ‖a - b‖ + L * δ := add_le_add ((hControl h₁ t ht).2.2.2 _ _ _) hSame
    _ ≤ (B + L) * (‖a - b‖ + δ) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) hδ)

end CompositionalNetwork
