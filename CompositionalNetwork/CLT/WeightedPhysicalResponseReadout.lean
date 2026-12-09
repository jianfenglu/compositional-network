import CompositionalNetwork.CLT.Proposition43
import CompositionalNetwork.CLT.WeightedResponseKernel

/-! Exact physical reads of the deterministic response for Appendix C.10. -/
namespace CompositionalNetwork.CLT

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open MeasureTheory Set
open scoped ENNReal NNReal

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

private noncomputable def responseStateReadout (hT : 0 ≤ T) (t : Icc (0:ℝ) T) :
    PhysicalForcing T ρ →L[ℝ] ResponseStates (ForwardDataHilbert ρ) (AdjointDataHilbert ρ) :=
  (ContinuousMap.evalCLM ℝ t).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (m.coeff.solve hT))

/-- Forward response applied at the actual incoming grid depth. -/
noncomputable def weightedForwardResponseEval (hT : 0 ≤ T) (t : Icc (0:ℝ) T) (s : Depth) :
    PhysicalForcing T ρ →L[ℝ] ForwardDataHilbert ρ :=
  (ContinuousMap.evalCLM ℝ s).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (m.responseStateReadout hT t))

/-- Outgoing adjoint response (the caller supplies the exact next depth). -/
noncomputable def weightedAdjointResponseEval (hT : 0 ≤ T) (t : Icc (0:ℝ) T) (s : Depth) :
    PhysicalForcing T ρ →L[ℝ] AdjointDataHilbert ρ :=
  (ContinuousMap.evalCLM ℝ s).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (m.responseStateReadout hT t))

/-- Evaluation of the actual canonical q representative, with no a.e.
replacement at the drawn label. -/
noncomputable def weightedParameterResponseEval (hT : 0 ≤ T) (t : Icc (0:ℝ) T)
    (s : Depth) (a : Θ) : PhysicalForcing T ρ →L[ℝ] Θ :=
  (BoundedContinuousFunction.evalCLM ℝ (s,a)).comp ((ContinuousMap.evalCLM ℝ t).comp
    ((m.point.profile hT).comp ((ContinuousLinearMap.fst ℝ _ _).comp (m.coeff.solve hT))))

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X]
  [BorelSpace Z] [SecondCountableTopology Z] in
@[simp] theorem weightedForwardResponseEval_apply (hT : 0 ≤ T) (t : Icc (0:ℝ) T) (s : Depth)
    (w : PhysicalForcing T ρ) :
    m.weightedForwardResponseEval hT t s w = ((m.coeff.solve hT w).1 t).1 s := rfl

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X]
  [BorelSpace Z] [SecondCountableTopology Z] in
@[simp] theorem weightedAdjointResponseEval_apply (hT : 0 ≤ T) (t : Icc (0:ℝ) T) (s : Depth)
    (w : PhysicalForcing T ρ) :
    m.weightedAdjointResponseEval hT t s w = ((m.coeff.solve hT w).1 t).2 s := rfl

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X]
  [BorelSpace Z] [SecondCountableTopology Z] in
@[simp] theorem weightedParameterResponseEval_apply (hT : 0 ≤ T) (t : Icc (0:ℝ) T) (s : Depth)
    (a : Θ) (w : PhysicalForcing T ρ) :
    m.weightedParameterResponseEval hT t s a w = m.responseRepresentative hT w t (s,a) := by
  simp only [weightedParameterResponseEval,responseRepresentative,ContinuousLinearMap.comp_apply,
    ContinuousMap.evalCLM_apply,BoundedContinuousFunction.evalCLM_apply]
  rfl

/-- The native (G,C) term before first-label centering. -/
noncomputable def weightedForwardParameterReadout (hT : 0 ≤ T) (t : Icc (0:ℝ) T)
    (s : Depth) (a : Θ) : PhysicalForcing T ρ →L[ℝ] ForwardDataHilbert ρ :=
  (m.forward_parameter_matrix t (s,a)).comp (m.weightedParameterResponseEval hT t s a)

/-- The native (H,D) term before first-label centering. -/
noncomputable def weightedAdjointParameterReadout (hT : 0 ≤ T) (t : Icc (0:ℝ) T)
    (s : Depth) (a : Θ) : PhysicalForcing T ρ →L[ℝ] AdjointDataHilbert ρ :=
  (m.adjoint_parameter_matrix t (s,a)).comp (m.weightedParameterResponseEval hT t s a)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X]
  [BorelSpace Z] [SecondCountableTopology Z] in
/-- This pointwise formula uses the sampled derivative, the actual
characteristic label, and the original canonical representative. -/
theorem weightedForwardParameterReadout_ae (hT : 0 ≤ T) (t : Icc (0:ℝ) T)
    (s : Depth) (a : Θ) (w : PhysicalForcing T ρ) :
    m.weightedForwardParameterReadout hT t s a w =ᵐ[ρ.map Prod.fst] fun x =>
      continuumParameterPartial φ (z t s x) (m.G t s a)
        (m.responseRepresentative hT w t (s,a)) := by
  rw [weightedForwardParameterReadout,ContinuousLinearMap.comp_apply,weightedParameterResponseEval_apply]
  exact m.forward_parameter_apply t s a (m.responseRepresentative hT w t (s,a))

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X]
  [BorelSpace Z] [SecondCountableTopology Z] in
theorem weightedAdjointParameterReadout_ae (hT : 0 ≤ T) (t : Icc (0:ℝ) T)
    (s : Depth) (a : Θ) (w : PhysicalForcing T ρ) :
    m.weightedAdjointParameterReadout hT t s a w =ᵐ[ρ] fun xy =>
      (parameterStatePartial φ (z t s xy.1,m.G t s a)
        (m.responseRepresentative hT w t (s,a))).adjoint (p t s xy.1 xy.2) := by
  rw [weightedAdjointParameterReadout,ContinuousLinearMap.comp_apply,weightedParameterResponseEval_apply]
  exact m.adjoint_parameter_apply t s a (m.responseRepresentative hT w t (s,a))


set_option maxSynthPendingDepth 3 in
omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X]
  [BorelSpace Z] [SecondCountableTopology Z] in
/-- Both centerings of a physical parameter-weighted kernel, under the
true depth marginals and with the canonical response evaluated at the
very first kernel label (including on its diagonal). -/
theorem physicalParameterWeighted_two_centered
    (hT : 0 ≤ T) (t : Icc (0:ℝ) T) (s r : Depth)
    (w : Θ → PhysicalForcing T ρ)
    (hw : Integrable w (depthMarginal μ₀ r))
    (hw₀ : (∫ b, w b ∂depthMarginal μ₀ r) = 0)
    {CF CP : ℝ}
    (hFm : ∀ v, AEStronglyMeasurable (fun a => m.weightedForwardParameterReadout hT t s a v)
      (depthMarginal μ₀ s))
    (hPm : ∀ v, AEStronglyMeasurable (fun a => m.weightedAdjointParameterReadout hT t s a v)
      (depthMarginal μ₀ s))
    (hFb : ∀ a, ‖m.weightedForwardParameterReadout hT t s a‖ ≤ CF)
    (hPb : ∀ a, ‖m.weightedAdjointParameterReadout hT t s a‖ ≤ CP) :
    let g := twoCenteredWeightedKernel (depthMarginal μ₀ s)
      (m.weightedForwardParameterReadout hT t s) CF hFm hFb w
    let p := twoCenteredWeightedKernel (depthMarginal μ₀ s)
      (m.weightedAdjointParameterReadout hT t s) CP hPm hPb w
    (∀ b, (∫ a, g a b ∂depthMarginal μ₀ s) = 0 ∧ (∫ a, p a b ∂depthMarginal μ₀ s) = 0) ∧
    (∀ a, (∫ b, g a b ∂depthMarginal μ₀ r) = 0 ∧ (∫ b, p a b ∂depthMarginal μ₀ r) = 0) := by
  intro g p
  constructor
  · intro b
    exact ⟨twoCenteredWeightedKernel_integral_left _ _ _ hFm hFb w b,
      twoCenteredWeightedKernel_integral_left _ _ _ hPm hPb w b⟩
  · intro a
    exact ⟨twoCenteredWeightedKernel_integral_right _ _ _ _ hFm hFb w a hw hw₀,
      twoCenteredWeightedKernel_integral_right _ _ _ _ hPm hPb w a hw hw₀⟩

end PhysicalResponseModel
end CompositionalNetwork.CLT
