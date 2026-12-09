module

public import CompositionalNetwork.CLT.ActualRemainderDataRows

/-! Actual raw remainders have a.e. strong measurability from that of the
underlying fields; no measurability of a chosen noncanonical representative
is used in the parameter Bochner integral. -/

public section
namespace CompositionalNetwork.CLT

open MeasureTheory
open scoped NNReal

variable {Ω Z Θ E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {μ : Measure Ω}

private theorem ae_clmApply
    {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {M : Ω → U →L[ℝ] V} {v : Ω → U}
    (hM : AEStronglyMeasurable M μ) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun ω => M ω (v ω)) μ :=
  ((continuous_fst.clm_apply continuous_snd) :
    Continuous (fun p : (U →L[ℝ] V) × U => p.1 p.2)).comp_aestronglyMeasurable (hM.prodMk hv)

private theorem aestronglyMeasurable_adjointApply
    {J : Ω → E →L[ℝ] Z} {p : Ω → Z} (hJ : AEStronglyMeasurable J μ)
    (hp : AEStronglyMeasurable p μ) :
    AEStronglyMeasurable (fun ω => (J ω).adjoint (p ω)) μ :=
  ae_clmApply (ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable hJ) hp

set_option maxHeartbeats 700000 in
omit [CompleteSpace Θ] in
theorem aestronglyMeasurable_transposeRowRemainder
    (A : Z × Θ → E →L[ℝ] Z) (hA : Continuous A) (hD : Continuous (fderiv ℝ A))
    {x gq : Ω → Z × Θ} {p p' h : Ω → Z} (δ : ℝ)
    (hx : AEStronglyMeasurable x μ) (hgq : AEStronglyMeasurable gq μ)
    (hp : AEStronglyMeasurable p μ) (hp' : AEStronglyMeasurable p' μ)
    (hh : AEStronglyMeasurable h μ) :
    AEStronglyMeasurable (fun ω =>
      transposeRowRemainder A (x ω) (gq ω).1 (gq ω).2 (p ω) (p' ω) (h ω) δ) μ := by
  have hAx : AEStronglyMeasurable (fun ω => A (x ω)) μ := hA.comp_aestronglyMeasurable hx
  have hAx' : AEStronglyMeasurable (fun ω => A (x ω + δ • gq ω)) μ :=
    hA.comp_aestronglyMeasurable (hx.add (hgq.const_smul δ))
  have hDx : AEStronglyMeasurable (fun ω => fderiv ℝ A (x ω) (gq ω)) μ :=
    ae_clmApply (hD.comp_aestronglyMeasurable hx) hgq
  have h₁ := aestronglyMeasurable_adjointApply hAx' (hp'.add (hh.const_smul δ))
  have h₂ := aestronglyMeasurable_adjointApply hAx hp
  have h₃ := ((aestronglyMeasurable_adjointApply hAx hh).add
    (aestronglyMeasurable_adjointApply hDx hp)).const_smul δ
  exact (h₁.sub h₂).sub h₃

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {ρ : Measure (X × Y)}
  {φ : Z → Θ → Z} {K K₃ : ℝ≥0}

omit [CompleteSpace Z] [CompleteSpace Θ] in
theorem aestronglyMeasurable_forwardTaylorRemainderRaw
    (hReg : ContinuumResidualRegularity φ K) {z g : X → Z} (a q : Θ) (δ : ℝ)
    (hz : AEStronglyMeasurable z (ρ.map Prod.fst)) (hg : AEStronglyMeasurable g (ρ.map Prod.fst)) :
    AEStronglyMeasurable (forwardTaylorRemainderRaw φ z g a q δ) (ρ.map Prod.fst) := by
  have ha : AEStronglyMeasurable (fun _ : X => a) (ρ.map Prod.fst) := aestronglyMeasurable_const
  have haq : AEStronglyMeasurable (fun _ : X => a + δ • q) (ρ.map Prod.fst) :=
    aestronglyMeasurable_const
  have hφ := hReg.smooth.continuous
  have hZ := (lipschitz_uncurry_from_partials
    hReg.statePartial_state_lipschitz hReg.statePartial_parameter_lipschitz).continuous
  have hΘ := (lipschitz_uncurry_from_partials
    hReg.parameterPartial_state_lipschitz hReg.parameterPartial_parameter_lipschitz).continuous
  have h₁ := hφ.comp_aestronglyMeasurable ((hz.add (hg.const_smul δ)).prodMk haq)
  have h₂ := hφ.comp_aestronglyMeasurable (hz.prodMk ha)
  have h₃ := ae_clmApply (hZ.comp_aestronglyMeasurable (hz.prodMk ha)) hg
  have h₄ := ae_clmApply (hΘ.comp_aestronglyMeasurable (hz.prodMk ha))
    (aestronglyMeasurable_const (b := q) : AEStronglyMeasurable (fun _ : X => q) (ρ.map Prod.fst))
  exact ((h₁.sub h₂).sub ((h₃.add h₄).const_smul δ)).const_smul δ

omit [CompleteSpace Θ] in
theorem aestronglyMeasurable_adjointTaylorRemainderRaw
    (hReg : ContinuumResidualRegularity φ K) (h3 : ContDiff ℝ 3 (Function.uncurry φ))
    (hB : JointThirdBound φ K₃) {z g : X → Z} (a q : Θ) {p p' h : X × Y → Z} (δ : ℝ)
    (hz : AEStronglyMeasurable z (ρ.map Prod.fst)) (hg : AEStronglyMeasurable g (ρ.map Prod.fst))
    (hp : AEStronglyMeasurable p ρ) (hp' : AEStronglyMeasurable p' ρ) (hh : AEStronglyMeasurable h ρ) :
    AEStronglyMeasurable (adjointTaylorRemainderRaw φ z g a q p p' h δ) ρ := by
  obtain ⟨_, _, hD⟩ := exists_actualStateJacobianTaylor h3 K₃ hB
  have hA := (lipschitz_uncurry_from_partials
    hReg.statePartial_state_lipschitz hReg.statePartial_parameter_lipschitz).continuous
  have hZ := (hz.comp_aemeasurable (μ := ρ) measurable_fst.aemeasurable).prodMk
    (aestronglyMeasurable_const (b := a))
  have hG := (hg.comp_aemeasurable (μ := ρ) measurable_fst.aemeasurable).prodMk
    (aestronglyMeasurable_const (b := q))
  exact (aestronglyMeasurable_transposeRowRemainder _ hA hD.continuous δ hZ hG hp hp' hh).const_smul δ

theorem aestronglyMeasurable_parameterTaylorRemainderRaw
    (hReg : ContinuumResidualRegularity φ K) (h3 : ContDiff ℝ 3 (Function.uncurry φ))
    (hB : JointThirdBound φ K₃) {z g : X → Z} (a q : Θ) {p p' h : X × Y → Z} (δ : ℝ)
    (hz : AEStronglyMeasurable z (ρ.map Prod.fst)) (hg : AEStronglyMeasurable g (ρ.map Prod.fst))
    (hp : AEStronglyMeasurable p ρ) (hp' : AEStronglyMeasurable p' ρ) (hh : AEStronglyMeasurable h ρ) :
    AEStronglyMeasurable (parameterTaylorRemainderRaw φ z g a q p p' h δ) ρ := by
  obtain ⟨_, _, hD⟩ := exists_actualParameterJacobianTaylor h3 K₃ hB
  have hA := (lipschitz_uncurry_from_partials
    hReg.parameterPartial_state_lipschitz hReg.parameterPartial_parameter_lipschitz).continuous
  have hZ := (hz.comp_aemeasurable (μ := ρ) measurable_fst.aemeasurable).prodMk
    (aestronglyMeasurable_const (b := a))
  have hG := (hg.comp_aemeasurable (μ := ρ) measurable_fst.aemeasurable).prodMk
    (aestronglyMeasurable_const (b := q))
  exact (aestronglyMeasurable_transposeRowRemainder _ hA hD.continuous δ hZ hG hp hp' hh).const_smul (-δ⁻¹)

end CompositionalNetwork.CLT
