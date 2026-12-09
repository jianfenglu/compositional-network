import CompositionalNetwork.CLT.NativeFiniteFluctuation
import CompositionalNetwork.CLT.ActualTaylorRows
import CompositionalNetwork.LLN.ParameterCouplingVelocity
import Mathlib.Analysis.Normed.Group.Bounded

/-! Integrability of the actual finite-grid data kernels, from continuity
and compactness of the manuscript's data support. -/

namespace CompositionalNetwork.CLT

open Set MeasureTheory Filter
open scoped NNReal

private theorem integrable_of_continuous_compact_data
    {Ω U : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω]
    [NormedAddCommGroup U] {ρ : Measure Ω} [IsFiniteMeasure ρ] {f : Ω → U}
    (hρ : IsCompact ρ.support) (hf : Continuous f) :
    Integrable f ρ := by
  obtain ⟨B,hB⟩ := (hρ.image hf).isBounded.exists_norm_le
  refine Integrable.of_bound hf.aestronglyMeasurable B ?_
  filter_upwards [ρ.support_mem_ae] with x hx
  exact hB (f x) ⟨x,hx,rfl⟩

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  {φ : Z → Θ → Z}

set_option maxHeartbeats 1500000 in
omit [NormedSpace ℝ X] in
/-- All three data integrands in the actual parameter comparison
(the full nonlinear row, its base, and the linear response) are truly
Bochner integrable. -/
theorem parameterGridDataIntegrable
    {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {K K₃ : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    (h3 : ContDiff ℝ 3 (Function.uncurry φ)) (hB : JointThirdBound φ K₃)
    {z g : X → Z} {p p' h : X × Z → Z} (a q : Θ) (δ : ℝ)
    (hz : Continuous z) (hg : Continuous g) (hp : Continuous p)
    (hp' : Continuous p') (hh : Continuous h) :
    let J := Function.uncurry (continuumParameterPartial φ)
    Integrable (fun xy : X × Z =>
      (J (z xy.1 + δ • g xy.1, a + δ • q)).adjoint (p' xy + δ • h xy)) ρ ∧
    Integrable (fun xy : X × Z => (J (z xy.1,a)).adjoint (p xy)) ρ ∧
    Integrable (fun xy : X × Z => (J (z xy.1,a)).adjoint (h xy) +
      (fderiv ℝ J (z xy.1,a) (g xy.1,q)).adjoint (p xy)) ρ := by
  intro J
  obtain ⟨_,_,hJd⟩ := exists_actualParameterJacobianTaylor h3 K₃ hB
  have hJ : Continuous J :=
    (lipschitz_uncurry_from_partials hReg.parameterPartial_state_lipschitz
      hReg.parameterPartial_parameter_lipschitz).continuous
  have hx : Continuous (fun xy : X × Z => (z xy.1, a)) :=
    (hz.comp continuous_fst).prodMk continuous_const
  have hv : Continuous (fun xy : X × Z => (g xy.1, q)) :=
    (hg.comp continuous_fst).prodMk continuous_const
  have hxp : Continuous (fun xy : X × Z => (z xy.1+δ • g xy.1, a+δ • q)) :=
    ((hz.comp continuous_fst).add (continuous_const.smul (hg.comp continuous_fst))).prodMk continuous_const
  have h1 := (ContinuousLinearMap.adjoint.continuous.comp (hJ.comp hxp)).clm_apply
    (hp'.add ((continuous_const : Continuous (fun _ : X × Z => δ)).smul hh))
  have h2 := (ContinuousLinearMap.adjoint.continuous.comp (hJ.comp hx)).clm_apply hp
  have h3a := (ContinuousLinearMap.adjoint.continuous.comp (hJ.comp hx)).clm_apply hh
  have h4 := (ContinuousLinearMap.adjoint.continuous.comp ((hJd.continuous.comp hx).clm_apply hv)).clm_apply hp
  exact ⟨integrable_of_continuous_compact_data hρ h1,
    integrable_of_continuous_compact_data hρ h2,
    integrable_of_continuous_compact_data hρ (h3a.add h4)⟩

set_option maxHeartbeats 1800000 in
omit [BorelSpace X] [SecondCountableTopology X] [BorelSpace Z] [SecondCountableTopology Z] in
/-- The actual finite G/H and exact solved continuum fields all have the
data continuity needed for the physical kernel integrals, at every grid index. -/
theorem actualGridDataContinuous
    [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
    {T : ℝ} {ρ : Measure (X × Z)} {V : X →L[ℝ] Z}
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (L : ℕ+) (θ : Fin L → Θ)
    (hφ : ∀ a, Differentiable ℝ (fun z => φ z a)) (i : Fin (L.val+1)) :
    Continuous (z t (llnDepthGrid L i)) ∧
    Continuous (fun xy : X × Z => p t (llnDepthGrid L i) xy.1 xy.2) ∧
    Continuous (forwardGridFluctuation L V φ θ (z t) i) ∧
    Continuous (fun xy : X × Z => adjointGridFluctuation L V φ hφ θ (p t) i xy.1 xy.2) := by
  let s : Depth := ⟨llnDepthGrid L i, llnDepthGrid_mem_unitInterval L i⟩
  letI : IsProbabilityMeasure (μ t) := h.isProbabilityMeasure ⟨t,ht⟩
  have hz := continuumForward_continuous_data (μ t) K hReg.state_lipschitz hReg.parameter_lipschitz
    hReg.zero (h.forward t ht) s
  have hp := continuumAdjoint_continuous_data (μ t) K hReg.state_lipschitz hReg.parameter_lipschitz
    hReg.zero hReg.statePartial_state_lipschitz hReg.statePartial_parameter_lipschitz hReg.state_bound
    (h.forward t ht) (h.adjoint t ht) (finiteSolution_profile_bounds h K hReg t ht).2 s
  have hzL := (continuous_forwardState L (fun a => (hReg.state_lipschitz a).continuous) θ i).comp V.continuous
  have hpL := continuous_networkAdjoint_input_label L hReg θ V i
  exact ⟨hz, hp, continuous_const.smul (hzL.sub hz), continuous_const.smul (hpL.sub hp)⟩

end CompositionalNetwork.CLT
