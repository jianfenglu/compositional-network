import CompositionalNetwork.CLT.WeightedPhysicalResponseReadout
import CompositionalNetwork.CLT.WeightedSampledStateOperators
import CompositionalNetwork.CLT.ActualFluctuationDepthDefects

/-! Fixed-time native state reads for the three remaining branches of (224). -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter
open scoped ENNReal NNReal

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
omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X]
  [BorelSpace Z] [SecondCountableTopology Z] [IsProbabilityMeasure ρ] in
/-- Uniform boundedness of the actual forward evaluation, including both
genuine time and depth restrictions. -/
theorem norm_weightedForwardResponseEval_le (hT : 0 ≤ T) (t : Icc (0:ℝ) T) (s : Depth) :
    ‖m.weightedForwardResponseEval hT t s‖ ≤ ‖m.coeff.solve hT‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro w
  rw [weightedForwardResponseEval_apply]
  let Y := m.coeff.solve hT w
  calc
    _ ≤ ‖(Y.1 t).1‖ := ContinuousMap.norm_coe_le_norm _ _
    _ ≤ ‖Y.1 t‖ := norm_fst_le _
    _ ≤ ‖Y.1‖ := ContinuousMap.norm_coe_le_norm _ _
    _ ≤ ‖Y‖ := norm_fst_le _
    _ ≤ _ := (m.coeff.solve hT).le_opNorm _

set_option maxSynthPendingDepth 3 in
omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X]
  [BorelSpace Z] [SecondCountableTopology Z] [IsProbabilityMeasure ρ] in
/-- Uniform boundedness of the actual outgoing adjoint evaluation. -/
theorem norm_weightedAdjointResponseEval_le (hT : 0 ≤ T) (t : Icc (0:ℝ) T) (s : Depth) :
    ‖m.weightedAdjointResponseEval hT t s‖ ≤ ‖m.coeff.solve hT‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro w
  rw [weightedAdjointResponseEval_apply]
  let Y := m.coeff.solve hT w
  calc
    _ ≤ ‖(Y.1 t).2‖ := ContinuousMap.norm_coe_le_norm _ _
    _ ≤ ‖Y.1 t‖ := norm_snd_le _
    _ ≤ ‖Y.1‖ := ContinuousMap.norm_coe_le_norm _ _
    _ ≤ ‖Y‖ := norm_fst_le _
    _ ≤ _ := (m.coeff.solve hT).le_opNorm _

set_option maxSynthPendingDepth 3 in
/-- The native (G,A), (H,A), and (H,B) maps from genuine forcing paths;
the outgoing depth r is independent of incoming s in (H,A). -/
structure NativeWeightedStateReadouts (hT : 0 ≤ T)
    (t : Icc (0:ℝ) T) (s r : Depth) (M : ℝ) where
  forwardA : Θ → PhysicalForcing T ρ →L[ℝ] ForwardDataHilbert ρ
  adjointA : Θ → PhysicalForcing T ρ →L[ℝ] AdjointDataHilbert ρ
  adjointB : Θ → PhysicalForcing T ρ →L[ℝ] AdjointDataHilbert ρ
  continuous_forwardA : Continuous forwardA
  continuous_adjointA : Continuous adjointA
  continuous_adjointB : Continuous adjointB
  uniform : ∀ a, ‖forwardA a‖ ≤ M ∧ ‖adjointA a‖ ≤ M ∧ ‖adjointB a‖ ≤ M
  forward_ae : ∀ a w, forwardA a w =ᵐ[ρ.map Prod.fst] fun x =>
    continuumStatePartial φ (z t s x) (m.G t s a) (m.weightedForwardResponseEval hT t s w x)
  adjoint_ae : ∀ a w, adjointA a w =ᵐ[ρ] fun xy =>
    (continuumStatePartial φ (z t s xy.1) (m.G t s a)).adjoint (m.weightedAdjointResponseEval hT t r w xy)
  cross_ae : ∀ a w, adjointB a w =ᵐ[ρ] fun xy =>
    (stateStatePartial φ (z t s xy.1,m.G t s a) (m.weightedForwardResponseEval hT t s w xy.1)).adjoint
      (p t s xy.1 xy.2)

set_option maxSynthPendingDepth 3 in
omit [NormedSpace ℝ X] in
/-- Bounded actual classes and actual operator-valued first-label continuity.
No artificial centered state or independent response copy is installed. -/
theorem exists_nativeWeightedStateReadouts (hT : 0 ≤ T) (K K₃ : ℝ≥0)
    (hReg : ContinuumResidualRegularity φ K)
    (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (h₂ : ∀ q, ‖stateStatePartial φ q‖ ≤ (K:ℝ))
    (t : Icc (0:ℝ) T) (s r : Depth)
    (hz : Continuous (fun x : X => z t s x))
    (hp : Continuous (fun xy : X × Z => p t s xy.1 xy.2))
    (hG : Continuous (m.G t s))
    {M : ℝ} (hM : 0 ≤ M) (hpB : ∀ᵐ xy ∂ρ, ‖p t s xy.1 xy.2‖ ≤ M) :
    Nonempty (m.NativeWeightedStateReadouts hT t s r
      ((K:ℝ)*(1+M)*‖m.coeff.solve hT‖)) := by
  obtain ⟨A,Aadj,hA,hAa,hAn,hAf,hAaf⟩ :=
    exists_weightedSampledStateMultipliers ρ hReg (fun x => z t s x) (m.G t s) hz hG
  obtain ⟨C,hC,hCn,hCf⟩ := exists_weightedSampledStateAdjointCross ρ K K₃ h₃ hK₃ h₂
    (fun x => z t s x) (fun xy => p t s xy.1 xy.2) (m.G t s) hz hp hG hM hpB
  let eg := m.weightedForwardResponseEval hT t s
  let ep := m.weightedAdjointResponseEval hT t r
  have hg := m.norm_weightedForwardResponseEval_le hT t s
  have hv := m.norm_weightedAdjointResponseEval_le hT t r
  refine ⟨{
    forwardA := fun a => (A a).comp eg
    adjointA := fun a => (Aadj a).comp ep
    adjointB := fun a => (C a).comp eg
    continuous_forwardA := hA.clm_comp_const eg
    continuous_adjointA := hAa.clm_comp_const ep
    continuous_adjointB := hC.clm_comp_const eg
    uniform := ?_
    forward_ae := fun a w => hAf a (eg w)
    adjoint_ae := fun a w => hAaf a (ep w)
    cross_ae := fun a w => hCf a (eg w)
  }⟩
  intro a
  have hK₁ : (K:ℝ) ≤ (K:ℝ)*(1+M) := by nlinarith only [mul_nonneg K.coe_nonneg hM]
  have hK₂ : (K:ℝ)*M ≤ (K:ℝ)*(1+M) := by nlinarith only [K.coe_nonneg]
  exact ⟨((A a).opNorm_comp_le _).trans (mul_le_mul ((hAn a).1.trans hK₁) hg
      (norm_nonneg _) (by positivity)),
    ((Aadj a).opNorm_comp_le _).trans (mul_le_mul ((hAn a).2.trans hK₁) hv
      (norm_nonneg _) (by positivity)),
    ((C a).opNorm_comp_le _).trans (mul_le_mul ((hCn a).trans hK₂) hg
      (norm_nonneg _) (by positivity))⟩

end PhysicalResponseModel
end CompositionalNetwork.CLT
