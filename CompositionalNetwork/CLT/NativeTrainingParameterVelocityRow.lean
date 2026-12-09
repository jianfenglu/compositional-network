import CompositionalNetwork.CLT.NativeTrainingParameterPathIntegration

/-! Exact native (279) with the incoming/outgoing adjoint displacement
retained and the real raw Taylor integral explicitly exposed. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter PhysicalResponseModel
open scoped ENNReal NNReal Interval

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
  (m : PhysicalResponseModel T ρ φ μ₀ μ z p)

noncomputable def nativeTrainingParameterRemainder
    (t : Icc (0 : ℝ) T) (L : ℕ+) (a : Fin L → Θ) (j : Fin L) : Θ :=
  let s := layerDepth L j
  let s' := llnDepthGrid L j.succ
  let hDiff : ∀ a, Differentiable ℝ (fun z => φ z a) := fun b =>
    hφ.differentiable_one.comp (differentiable_id.prodMk (differentiable_const (c:=b)))
  ∫ xy, parameterTaylorRemainderRaw φ (z t s)
       (forwardGridFluctuation L V φ (N.trained L t a) (z t) j.castSucc)
       (m.G t s (a j)) (parameterGridFluctuation L (N.trained L t a) (N.auxVector L t a) j)
       (fun xy => p t s xy.1 xy.2) (fun xy => p t s' xy.1 xy.2)
       (fun xy => adjointGridFluctuation L V φ hDiff (N.trained L t a) (p t) j.succ xy.1 xy.2)
       (Real.sqrt (L.val : ℝ))⁻¹ xy ∂ρ

set_option maxHeartbeats 1500000 in
theorem nativeTraining_parameterErrorVelocity_row
    (hT : 0 < T) (w : PhysicalForcing T ρ)
    (K₃ : ℝ≥0) (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (t : Icc (0 : ℝ) T) (L : ℕ+) (a : Fin L → Θ) (j : Fin L)
    (Fbar : (ForwardDataHilbert ρ × AdjointDataHilbert ρ) →L[ℝ] Θ)
    (hFbar : ∀ v : ResponseStates (ForwardDataHilbert ρ) (AdjointDataHilbert ρ),
      m.point.f t v (layerDepth L j,a j) =
        Fbar (v.1 (layerDepth L j),v.2 (layerDepth L j))) :
    let s := layerDepth L j
    let r := nativeLayerGridDepth L j.succ
    let Y := m.coeff.solve hT.le w
    let vhat := (Y.1 t).2
    let eG := nativeTrainingForwardClass hρ h hReg N t L a j.castSucc-(Y.1 t).1 s
    let eH := nativeTrainingAdjointClass hρ h hReg N t L a j.succ-vhat r
    let eQ := nativeTrainingParameterError hρ N m hT.le w L a t j
    nativeTrainingParameterErrorVelocity hρ N m hT.le w L a t j =
      m.point.mt (s,a j) t eQ + Fbar (eG,eH) +
      (Fbar (0,vhat r-vhat s) + nativeTrainingParameterRemainder hρ N m t L a j) := by
  let Q (u : ℝ) := parameterGridFluctuation L (N.trained L u a) (N.auxVector L u a) j
  let g := nativeTrainingForwardClass hρ h hReg N t L a j.castSucc
  let v := nativeTrainingAdjointClass hρ h hReg N t L a j.succ
  let R := nativeTrainingParameterRemainder hρ N m t L a j
  let s := layerDepth L j
  let r := nativeLayerGridDepth L j.succ
  let c := continuumTimeClamp hT.le
  let x := (s,a j)
  let Y := m.coeff.solve hT.le w
  let ghat := (Y.1 t).1 s
  let vhat := (Y.1 t).2
  let qhat := m.responseRepresentative hT.le w t x
  have hc : c t = t := Subtype.ext (coe_continuumTimeClamp hT.le t.property)
  have hD := N.parameterEquation L a j t t.property
  have hLocal := nativeTrainingParameterClass_deriv hρ h hReg N m K₃ h₃ hK₃ t L a j Fbar hFbar
  change HasDerivWithinAt Q (m.point.mt x t (Q t)+Fbar (g,v)+R) (Icc 0 T) t at hLocal
  have hL := UniqueDiffWithinAt.eq_deriv (Icc 0 T) (uniqueDiffOn_Icc hT t t.property) hD hLocal
  have hV : nativeTrainingParameterErrorVelocity hρ N m hT.le w L a t j =
      (m.point.mt x t (Q t)+Fbar (g,v)+R)-
        (m.point.mt x t qhat+Fbar (ghat,vhat s)) := by
    rw [nativeTrainingParameterErrorVelocity_apply]
    change nativeParameterErrorVelocityAt hρ N m hT.le w L a (c t) j = _
    rw [hc,nativeParameterErrorVelocityAt,nativeFiniteParameterVelocityAt,nativeCanonicalParameterVelocityAt_eq]
    rw [hL,hFbar]
    simp only [x,Y,ghat,vhat,s,qhat,PhysicalResponseModel.responseRepresentative]
  have hQ : nativeTrainingParameterError hρ N m hT.le w L a t j = Q t-qhat := by
    rw [nativeTrainingParameterError_apply]
    change nativeParameterErrorAt hρ N m hT.le w L a (c t) j = _
    rw [hc]
    simp only [nativeParameterErrorAt,nativeFiniteParameterAt,Q,qhat,x,s,
      PhysicalResponseModel.responseRepresentative]
  have hp : (g-ghat,v-vhat r)+(0,vhat r-vhat s) = (g,v)-(ghat,vhat s) := by
    apply Prod.ext
    · simp
    · simp
  change _ = m.point.mt x t _ + Fbar (g-ghat,v-vhat r) + (Fbar (0,vhat r-vhat s)+R)
  rw [hV,hQ,map_sub]
  calc
    _ = (m.point.mt x t (Q t)-m.point.mt x t qhat) + (Fbar (g,v)-Fbar (ghat,vhat s))+R := by abel
    _ = _ := by rw [← map_sub Fbar,← hp,map_add]; abel

end CompositionalNetwork.CLT

