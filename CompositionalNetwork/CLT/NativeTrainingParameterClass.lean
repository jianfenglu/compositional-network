import CompositionalNetwork.CLT.NativeTrainingAdjointClass
import CompositionalNetwork.CLT.NativeParameterLinearization
import CompositionalNetwork.CLT.ActualParameterVariation

/-! True finite parameter differential row in the same two Hilbert
coordinates as the deterministic response, with an actual Bochner
Taylor remainder rather than a hypothetical derivative residual. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] [ProperSpace Θ]
variable {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
  {V : X →L[ℝ] Z} {φ : Z → Θ → Z} {hφ : ContDiff ℝ 1 (Function.uncurry φ)}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
  (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
  {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
  (N : NativeFluctuationFamily T ρ hρ V φ hφ z p)

set_option maxHeartbeats 1500000 in
theorem nativeTrainingParameterClass_deriv
    (m : PhysicalResponseModel T ρ φ μ₀ μ z p)
    (K₃ : ℝ≥0) (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (t : Icc (0 : ℝ) T) (L : ℕ+) (a : Fin L → Θ) (j : Fin L)
    (Fbar : (ForwardDataHilbert ρ × AdjointDataHilbert ρ) →L[ℝ] Θ)
    (hFbar : ∀ v : ResponseStates (ForwardDataHilbert ρ) (AdjointDataHilbert ρ),
      m.point.f t v (layerDepth L j,a j) =
        Fbar (v.1 (layerDepth L j),v.2 (layerDepth L j))) :
    let s := layerDepth L j
    let s' := llnDepthGrid L j.succ
    let Q (u : ℝ) := parameterGridFluctuation L (N.trained L u a) (N.auxVector L u a) j
    let g := nativeTrainingForwardClass hρ h hReg N t L a j.castSucc
    let v := nativeTrainingAdjointClass hρ h hReg N t L a j.succ
    let hDiff : ∀ a, Differentiable ℝ (fun z => φ z a) := fun b =>
      hφ.differentiable_one.comp (differentiable_id.prodMk (differentiable_const (c:=b)))
    let R := ∫ xy, parameterTaylorRemainderRaw φ (z t s)
        (forwardGridFluctuation L V φ (N.trained L t a) (z t) j.castSucc)
        (m.G t s (a j)) (Q t)
        (fun xy => p t s xy.1 xy.2) (fun xy => p t s' xy.1 xy.2)
        (fun xy => adjointGridFluctuation L V φ hDiff (N.trained L t a) (p t) j.succ xy.1 xy.2)
        (Real.sqrt (L.val : ℝ))⁻¹ xy ∂ρ
    HasDerivWithinAt Q (m.point.mt (s,a j) t (Q t)+Fbar (g,v)+R) (Icc 0 T) t := by
  let s := layerDepth L j
  let s' := llnDepthGrid L j.succ
  let Q (u : ℝ) := parameterGridFluctuation L (N.trained L u a) (N.auxVector L u a) j
  let g := nativeTrainingForwardClass hρ h hReg N t L a j.castSucc
  let v := nativeTrainingAdjointClass hρ h hReg N t L a j.succ
  let b := m.G t s (a j)
  let hDiff : ∀ a, Differentiable ℝ (fun z => φ z a) := fun b =>
    hφ.differentiable_one.comp (differentiable_id.prodMk (differentiable_const (c:=b)))
  let gr := forwardGridFluctuation L V φ (N.trained L t a) (z t) j.castSucc
  let vr (xy : X × Z) := adjointGridFluctuation L V φ hDiff (N.trained L t a) (p t) j.succ xy.1 xy.2
  let J := Function.uncurry (continuumParameterPartial φ)
  let ep (xy : X × Z) := p t s xy.1 xy.2
  let ep' (xy : X × Z) := p t s' xy.1 xy.2
  let eu (xy : X × Z) := (z t s xy.1,b)
  let d := (Real.sqrt (L.val : ℝ))⁻¹
  let AA (xy : X × Z) := (J (eu xy)).adjoint (vr xy)
  let BB (xy : X × Z) := (stateParameterPartial φ (eu xy) (gr xy.1)).adjoint (ep xy)
  let CC (xy : X × Z) := (parameterParameterPartial φ (eu xy) (Q t)).adjoint (ep xy)
  let lin (xy : X × Z) := (J (eu xy)).adjoint (vr xy)+
    (fderiv ℝ J (eu xy) (gr xy.1,Q t)).adjoint (ep xy)
  let R := ∫ xy, parameterTaylorRemainderRaw φ (z t s) gr b (Q t) ep ep' vr d xy ∂ρ
  have hg : g =ᵐ[ρ.map Prod.fst] gr := MemLp.coeFn_toLp _
  have hg' : (fun xy : X × Z => g xy.1) =ᵐ[ρ] (fun xy => gr xy.1) :=
    hg.comp_tendsto (Measure.tendsto_ae_map measurable_fst.aemeasurable)
  have hv : v =ᵐ[ρ] vr := MemLp.coeFn_toLp _
  have haux : N.auxVector L t a j = b :=
    nativeFluctuationFamily_aux_eq_physicalModel hρ h K hReg m N t s (a j)
  obtain ⟨hz,hp,hgC,_⟩ := actualGridDataContinuous h hReg t t.property L (N.trained L t a) hDiff j.castSucc
  obtain ⟨_,hp',_,hvC⟩ := actualGridDataContinuous h hReg t t.property L (N.trained L t a) hDiff j.succ
  obtain ⟨hnew,hold,hlin⟩ := parameterGridDataIntegrable hρ hReg h₃ hK₃ b (Q t) d hz hgC hp hp' hvC
  have hDer := parameterGridFluctuation_linearized ρ hρ L V φ hφ z p
    (fun u => N.trained L u a) (fun u => N.auxVector L u a) t j
    (N.trained_ode L a t t.property) (N.aux_ode s (a j) t t.property)
  dsimp only at hDer
  rw [haux] at hDer
  specialize hDer hnew hold hlin
  change HasDerivWithinAt Q (-(∫ xy, lin xy ∂ρ)+R) (Icc 0 T) t at hDer
  obtain ⟨KJ,hJB⟩ := lipschitz_stateParameterPartial φ K₃ h₃ hK₃
  obtain ⟨KQ,hKQ⟩ := lipschitz_parameterParameterPartial φ K₃ h₃ hK₃
  have hJC : Continuous J := (lipschitz_uncurry_from_partials hReg.parameterPartial_state_lipschitz
    hReg.parameterPartial_parameter_lipschitz).continuous
  have hxC : Continuous eu := (hz.comp continuous_fst).prodMk continuous_const
  have hAd (f : X × Z → Θ →L[ℝ] Z) (hfc : Continuous f) (u : X × Z → Z) (hu : Continuous u) :
      Continuous (fun xy => (f xy).adjoint (u xy)) :=
    (ContinuousLinearMap.adjoint.continuous.comp hfc).clm_apply hu
  have hcomp {G : X × Z → Θ} (hG : Continuous G) : Integrable G ρ := by
    obtain ⟨M,hM⟩ := (hρ.image hG).isBounded.exists_norm_le
    refine Integrable.of_bound hG.aestronglyMeasurable M ?_
    filter_upwards [ρ.support_mem_ae] with xy hxy
    exact hM _ ⟨xy,hxy,rfl⟩
  have hAI : Integrable AA ρ := hcomp (hAd _ (hJC.comp hxC) _ hvC)
  have hBI : Integrable BB ρ := hcomp (hAd _
    ((hJB.continuous.comp hxC).clm_apply (hgC.comp continuous_fst)) _ hp)
  have hCI : Integrable CC ρ := hcomp (hAd _
    ((hKQ.continuous.comp hxC).clm_apply continuous_const) _ hp)
  have hL (xy : X × Z) : lin xy = AA xy+BB xy+CC xy := by
    have hd := (exists_actualParameterJacobianTaylor h₃ K₃ hK₃).1
    change AA xy+(fderiv ℝ J (eu xy) (gr xy.1,Q t)).adjoint (ep xy)=_
    rw [jointDerivative_split hd, map_add,ContinuousLinearMap.add_apply]
    change AA xy+(BB xy+CC xy)=_
    abel
  have hLa : (∫ xy, lin xy ∂ρ) = (∫ xy, AA xy ∂ρ)+(∫ xy, BB xy ∂ρ)+(∫ xy, CC xy ∂ρ) := by
    calc
      _ = ∫ xy, (AA+BB) xy + CC xy ∂ρ := integral_congr_ae (ae_of_all _ hL)
      _ = (∫ xy, (AA+BB) xy ∂ρ)+(∫ xy, CC xy ∂ρ) := integral_add (hAI.add hBI) hCI
      _ = _ := congrArg (fun w : Θ => w+(∫ xy, CC xy ∂ρ)) (integral_add hAI hBI)
  have hM : m.point.mt (s,a j) t (Q t) = -(∫ xy, CC xy ∂ρ) :=
    m.parameter_variation t s (a j) (Q t)
  let st : ResponseStates (ForwardDataHilbert ρ) (AdjointDataHilbert ρ) :=
    (ContinuousMap.const _ g,ContinuousMap.const _ v)
  have hF : Fbar (g,v) = -((∫ xy, BB xy ∂ρ)+(∫ xy, AA xy ∂ρ)) := by
    have he : Fbar (g,v) = m.point.f t st (s,a j) := (hFbar st).symm
    rw [he,m.parameter_forcing]
    congr 2
    · apply integral_congr_ae
      filter_upwards [hg'] with xy hxy
      change ((stateParameterPartial φ (eu xy)) (g xy.1)).adjoint (ep xy) = BB xy
      rw [hxy]
    · apply integral_congr_ae
      filter_upwards [hv] with xy hxy
      change (J (eu xy)).adjoint (v xy) = AA xy
      rw [hxy]
  have he : -(∫ xy, lin xy ∂ρ)+R = m.point.mt (s,a j) t (Q t)+Fbar (g,v)+R := by
    rw [hLa,hM,hF]; abel
  rw [he] at hDer
  exact hDer

end CompositionalNetwork.CLT

