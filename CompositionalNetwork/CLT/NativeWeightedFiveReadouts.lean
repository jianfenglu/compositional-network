import CompositionalNetwork.CLT.NativeWeightedStateReadouts
import CompositionalNetwork.CLT.NativeWeightedResponseNorm
import CompositionalNetwork.CLT.WeightedSampledParameterOperators
import CompositionalNetwork.CLT.ActualProfileDataModuli

/-! All five sampled readouts in (224), on one genuine response model. -/

namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter
open scoped ENNReal NNReal
open PhysicalResponseModel

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] {φ : Z → Θ → Z}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}

namespace PhysicalResponseModel
variable (m : PhysicalResponseModel T ρ φ μ₀ μ z p)

set_option maxSynthPendingDepth 3 in
set_option maxRecDepth 4096 in
/-- The exact three state readouts and two canonical parameter readouts
have uniform operator bounds and strong continuity in the actual label.
For (H,A), r is the genuine outgoing depth, not constrained to s. -/
theorem exists_nativeWeightedFiveReadouts
    (hT : 0 ≤ T) (hρ : IsCompact ρ.support) {V : X →L[ℝ] Z} (K K₃ : ℝ≥0)
    (hReg : ContinuumResidualRegularity φ K)
    (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (hZZ : ∀ q, ‖stateStatePartial φ q‖ ≤ (K:ℝ))
    (hZΘ : ∀ q, ‖parameterStatePartial φ q‖ ≤ (K:ℝ))
    (hMom : InitialPathMoment μ₀)
    {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    (hsol : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (t : Icc (0:ℝ) T) (s r : Depth),
      Nonempty (m.NativeWeightedStateReadouts hT t s r B) ∧
      (∀ w, Continuous (fun a => m.weightedForwardParameterReadout hT t s a w) ∧
        Continuous (fun a => m.weightedAdjointParameterReadout hT t s a w)) ∧
      ∀ a, ‖m.weightedForwardParameterReadout hT t s a‖ ≤ B ∧
        ‖m.weightedAdjointParameterReadout hT t s a‖ ≤ B := by
  obtain ⟨_,_,M,_,_,hM,hP⟩ := hsol.data_profiles_depth_time_moduli hρ hReg
  obtain ⟨_,_,hG,_⟩ := hsol.sampling_characteristic_moduli hT hρ hReg hMom
    m.G m.characteristic_zero m.characteristic_deriv
  let B₁ := (K:ℝ)*(1+M)*‖m.coeff.solve hT‖
  let B₂ := (K:ℝ)*(1+M)*(‖m.point.profile hT‖*‖m.coeff.solve hT‖)
  refine ⟨max B₁ B₂,(by positivity : 0 ≤ B₁).trans (le_max_left _ _),?_⟩
  intro t s r
  letI : IsProbabilityMeasure (μ t) := hsol.isProbabilityMeasure t
  have hz := continuumForward_continuous_data (μ t) K hReg.state_lipschitz
    hReg.parameter_lipschitz hReg.zero (hsol.forward t t.property) s
  have hp := continuumAdjoint_continuous_data (μ t) K hReg.state_lipschitz
    hReg.parameter_lipschitz hReg.zero hReg.statePartial_state_lipschitz
    hReg.statePartial_parameter_lipschitz hReg.state_bound
    (hsol.forward t t.property) (hsol.adjoint t t.property)
    (finiteSolution_profile_bounds hsol K hReg t t.property).2 s
  have hpB : ∀ᵐ xy ∂ρ, ‖p t s xy.1 xy.2‖ ≤ M :=
    ((hP t t.property t t.property s s).2).mono fun xy h => h.2
  have hc := (hG t t.property s).1
  obtain ⟨S⟩ := m.exists_nativeWeightedStateReadouts hT K K₃ hReg h₃ hK₃ hZZ t s r hz hp hc hM hpB
  have hF := m.weightedForwardParameterMatrix_geometry hReg t s hc
  have hD := m.weightedAdjointParameterMatrix_geometry K K₃ h₃ hK₃ hZΘ t s hc hM hpB
  refine ⟨⟨{
    forwardA := S.forwardA, adjointA := S.adjointA, adjointB := S.adjointB
    continuous_forwardA := S.continuous_forwardA
    continuous_adjointA := S.continuous_adjointA
    continuous_adjointB := S.continuous_adjointB
    uniform := fun a => ⟨(S.uniform a).1.trans (le_max_left _ _),
      (S.uniform a).2.1.trans (le_max_left _ _),(S.uniform a).2.2.trans (le_max_left _ _)⟩
    forward_ae := S.forward_ae, adjoint_ae := S.adjoint_ae, cross_ae := S.cross_ae
  }⟩,fun w => m.weightedParameterReadout_stronglyContinuous hT t s hF.1 hD.1 w,?_⟩
  intro a
  have hv := m.norm_weightedParameterResponseEval_le hT t s a
  have hK₁ : (K:ℝ) ≤ (K:ℝ)*(1+M) := by nlinarith only [mul_nonneg K.coe_nonneg hM]
  have hK₂ : (K:ℝ)*M ≤ (K:ℝ)*(1+M) := by nlinarith only [K.coe_nonneg]
  exact ⟨(((m.forward_parameter_matrix t (s,a)).opNorm_comp_le _).trans
      (mul_le_mul ((hF.2 a).trans hK₁) hv (norm_nonneg _) (by positivity))).trans (le_max_right _ _),
    (((m.adjoint_parameter_matrix t (s,a)).opNorm_comp_le _).trans
      (mul_le_mul ((hD.2 a).trans hK₂) hv (norm_nonneg _) (by positivity))).trans (le_max_right _ _)⟩

end PhysicalResponseModel
end CompositionalNetwork.CLT
