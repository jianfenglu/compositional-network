import CompositionalNetwork.CLT.NativeTrainingParameterVelocity
import CompositionalNetwork.CLT.NativeResponseGridRows
import CompositionalNetwork.CLT.NativeParameterErrorIntegrated

/-! The exact trained parameter path minus the pointwise linear response,
with its genuine continuous derivative on the physical time interval. -/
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
  (hT : 0 ≤ T) (w : PhysicalForcing T ρ) (L : ℕ+) (a : Fin L → Θ)

noncomputable def nativeFiniteParameterAt
    (t : Icc (0 : ℝ) T) (j : Fin L) : Θ :=
  parameterGridFluctuation L (N.trained L t a) (N.auxVector L t a) j

noncomputable def nativeFiniteParameterVelocityAt
    (t : Icc (0 : ℝ) T) (j : Fin L) : Θ :=
  Real.sqrt (L.val : ℝ) • (layerVelocity ρ hρ L V φ hφ (N.trained L t a) j -
    continuumCoordinateVelocity ρ φ (z t) (p t) (layerDepth L j) (N.auxVector L t a j))

noncomputable def nativeEvaluateTimePath {A E : Type*}
    [TopologicalSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : ℝ} (P : ResponsePath S (BoundedContinuousFunction A E)) (x : A) :
    ResponsePath S E :=
  ⟨fun t => P t x, (BoundedContinuousFunction.evalCLM ℝ x).continuous.comp P.continuous⟩

noncomputable def nativeCanonicalParameterVelocityPath (j : Fin L) :
    ResponsePath T Θ :=
  nativeEvaluateTimePath (m.point.profileRhs hT (m.coeff.solve hT w).1) (layerDepth L j,a j)

noncomputable def nativeCanonicalParameterVelocityAt
    (t : Icc (0 : ℝ) T) (j : Fin L) : Θ :=
  nativeCanonicalParameterVelocityPath m hT w L a j t

noncomputable def nativeParameterErrorAt
    (t : Icc (0 : ℝ) T) (j : Fin L) : Θ :=
  nativeFiniteParameterAt hρ N L a t j-
    m.point.profile hT (m.coeff.solve hT w).1 t (layerDepth L j,a j)

noncomputable def nativeParameterErrorVelocityAt
    (t : Icc (0 : ℝ) T) (j : Fin L) : Θ :=
  nativeFiniteParameterVelocityAt hρ N L a t j-nativeCanonicalParameterVelocityAt m hT w L a t j

noncomputable def nativeTrainingParameterError (u : ℝ) : PiLp 2 (fun _ : Fin L => Θ) :=
  WithLp.toLp 2 (nativeParameterErrorAt hρ N m hT w L a (continuumTimeClamp hT u))

noncomputable def nativeTrainingParameterErrorVelocity (u : ℝ) : PiLp 2 (fun _ : Fin L => Θ) :=
  WithLp.toLp 2 (nativeParameterErrorVelocityAt hρ N m hT w L a (continuumTimeClamp hT u))

theorem nativeTrainingParameterError_apply (t : ℝ) (j : Fin L) :
    nativeTrainingParameterError hρ N m hT w L a t j =
      nativeParameterErrorAt hρ N m hT w L a (continuumTimeClamp hT t) j := rfl

theorem nativeTrainingParameterErrorVelocity_apply (t : ℝ) (j : Fin L) :
    nativeTrainingParameterErrorVelocity hρ N m hT w L a t j =
      nativeParameterErrorVelocityAt hρ N m hT w L a (continuumTimeClamp hT t) j := rfl

set_option maxHeartbeats 750000 in
theorem nativeTrainingParameterError_continuous :
    Continuous (nativeTrainingParameterError hρ N m hT w L a) := by
  let Y := (m.coeff.solve hT w).1
  have he (j : Fin L) : Continuous (fun t : Icc (0:ℝ) T => nativeParameterErrorAt hρ N m hT w L a t j) := by
    let x := (layerDepth L j,a j)
    let ev : BoundedContinuousFunction (Depth × Θ) Θ →L[ℝ] Θ := BoundedContinuousFunction.evalCLM ℝ x
    have hθ := (continuous_apply j).comp ((N.trained_continuous L).comp
      (continuous_id.prodMk (continuous_const (y := a))))
    have ha := N.aux_continuous.comp (continuous_id.prodMk
      (continuous_const (y := x)))
    have hQ : Continuous (fun t : Icc (0:ℝ) T => nativeFiniteParameterAt hρ N L a t j) :=
      (hθ.sub ha).const_smul (Real.sqrt (L.val : ℝ))
    have hq : Continuous (fun t : Icc (0:ℝ) T => m.point.profile hT Y t x) :=
      ev.continuous.comp (m.point.profile hT Y).continuous
    unfold nativeParameterErrorAt
    exact hQ.sub hq
  have hcont := continuous_pi (fun j => (he j).comp (continuous_continuumTimeClamp hT))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin L => Θ)).comp hcont

set_option maxHeartbeats 750000 in
include h hReg in
theorem nativeTrainingParameterErrorVelocity_continuous :
    Continuous (nativeTrainingParameterErrorVelocity hρ N m hT w L a) := by
  have he (j : Fin L) : Continuous (fun t : Icc (0:ℝ) T => nativeParameterErrorVelocityAt hρ N m hT w L a t j) := by
    have hF : Continuous (fun t : Icc (0:ℝ) T => nativeFiniteParameterVelocityAt hρ N L a t j) :=
      nativeTrainingParameterVelocity_continuous hρ h hReg N L a j
    have hY : Continuous (fun t : Icc (0:ℝ) T => nativeCanonicalParameterVelocityAt m hT w L a t j) := by
      unfold nativeCanonicalParameterVelocityAt
      exact (nativeCanonicalParameterVelocityPath m hT w L a j).continuous
    unfold nativeParameterErrorVelocityAt
    exact hF.sub hY
  have hcont := continuous_pi (fun j => (he j).comp (continuous_continuumTimeClamp hT))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin L => Θ)).comp hcont

theorem nativeTrainingParameterError_zero :
    nativeTrainingParameterError hρ N m hT w L a 0=0 := by
  apply WithLp.ofLp_injective
  funext j
  change nativeTrainingParameterError hρ N m hT w L a 0 j=0
  rw [nativeTrainingParameterError_apply]
  have ht : continuumTimeClamp hT 0 = (⟨0,le_rfl,hT⟩ : Icc (0:ℝ) T) :=
    Subtype.ext (coe_continuumTimeClamp hT ⟨le_rfl,hT⟩)
  rw [ht,nativeParameterErrorAt,nativeFiniteParameterAt,N.parameterGridFluctuation_initial]
  simp only [m.point.profile_zero,BoundedContinuousFunction.coe_zero,Pi.zero_apply,sub_zero]

set_option maxHeartbeats 600000 in
omit [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] in
private theorem nativeFiniteParameterAt_hasDeriv
    (t : Icc (0:ℝ) T) (j : Fin L) :
    HasDerivWithinAt (fun u => nativeFiniteParameterAt hρ N L a (continuumTimeClamp hT u) j)
      (nativeFiniteParameterVelocityAt hρ N L a t j) (Icc 0 T) (t : ℝ) := by
  let Q (u : ℝ) := parameterGridFluctuation L (N.trained L u a) (N.auxVector L u a) j
  have hD : HasDerivWithinAt Q (nativeFiniteParameterVelocityAt hρ N L a t j) (Icc 0 T) (t : ℝ) :=
    N.parameterEquation L a j t t.property
  apply hD.congr_of_mem _ t.property
  intro u hu
  change Q (continuumTimeClamp hT u : ℝ) = Q u
  exact congrArg Q (coe_continuumTimeClamp hT hu)

set_option maxHeartbeats 500000 in
omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X]
  [BorelSpace Z] [SecondCountableTopology Z] [ProperSpace Θ] [IsProbabilityMeasure ρ] in
theorem nativeCanonicalParameterVelocityAt_eq
    (t : Icc (0:ℝ) T) (j : Fin L) :
    let x := (layerDepth L j,a j)
    let Y := (m.coeff.solve hT w).1
    nativeCanonicalParameterVelocityAt m hT w L a t j =
      m.point.mt x t (m.point.profile hT Y t x)+m.point.f t (Y t) x := by
  intro x Y
  simp only [nativeCanonicalParameterVelocityAt,nativeCanonicalParameterVelocityPath,
    nativeEvaluateTimePath,ContinuousMap.coe_mk,PointwiseParameterCoefficients.profileRhs,
    ContinuousMap.add_apply,pathOperator_apply,BoundedContinuousFunction.coe_add,Pi.add_apply,
    m.point.m_apply,x,Y]

theorem nativeEvaluateTimePath_primitive_apply
    {A E : Type*} [TopologicalSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {S : ℝ} (hS : 0 ≤ S) (P : ResponsePath S (BoundedContinuousFunction A E)) (x : A)
    (t : Icc (0:ℝ) S) :
    responsePrimitive hS P t x =
      ∫ r in 0..(t:ℝ), nativeEvaluateTimePath P x (continuumTimeClamp hS r) := by
  let ev : BoundedContinuousFunction A E →L[ℝ] E := BoundedContinuousFunction.evalCLM ℝ x
  have hPc : Continuous (fun u : ℝ => P (continuumTimeClamp hS u)) :=
    P.continuous.comp (continuous_continuumTimeClamp hS)
  have hi := hPc.intervalIntegrable (μ:=volume) 0 (t:ℝ)
  have hMap := (ev.intervalIntegral_comp_comm hi).symm
  rw [responsePrimitive_apply]
  exact hMap

set_option maxHeartbeats 800000 in
include h hReg in
theorem nativeTraining_rawCoordinate_integrated (t : ℝ) (ht : t ∈ Icc 0 T) (j : Fin L) :
    let c := continuumTimeClamp hT
    nativeFiniteParameterAt hρ N L a (c t) j =
      ∫ r in 0..t, nativeFiniteParameterVelocityAt hρ N L a (c r) j := by
  intro c
  let x := (layerDepth L j,a j)
  let F (u : ℝ) := nativeFiniteParameterAt hρ N L a (c u) j
  let f (u : ℝ) := nativeFiniteParameterVelocityAt hρ N L a (c u) j
  have hθ := (continuous_apply j).comp ((N.trained_continuous L).comp
    (continuous_id.prodMk (continuous_const (y := a))))
  have ha := N.aux_continuous.comp (continuous_id.prodMk (continuous_const (y := x)))
  have hF0 : Continuous (fun u : Icc (0:ℝ) T => nativeFiniteParameterAt hρ N L a u j) :=
    (hθ.sub ha).const_smul (Real.sqrt (L.val:ℝ))
  have hFc : Continuous F := hF0.comp (continuous_continuumTimeClamp hT)
  have hfc : Continuous f :=
    (nativeTrainingParameterVelocity_continuous hρ h hReg N L a j).comp (continuous_continuumTimeClamp hT)
  have hZ : F 0=0 := by
    have hc0 : (c 0:ℝ)=0 := coe_continuumTimeClamp hT ⟨le_rfl,hT⟩
    simp only [F,nativeFiniteParameterAt,hc0,N.parameterGridFluctuation_initial]
  have hright (r : ℝ) (hr : r ∈ Ioo 0 t) : HasDerivWithinAt F (f r) (Ioi r) r := by
    have hrT : r ∈ Ioo 0 T := ⟨hr.1,hr.2.trans_le ht.2⟩
    let σ : Icc (0:ℝ) T := ⟨r,hrT.1.le,hrT.2.le⟩
    have hEq : c r=σ := Subtype.ext (coe_continuumTimeClamp hT σ.property)
    have hd : HasDerivWithinAt F (f r) (Icc 0 T) r := by
      simpa only [f,hEq] using nativeFiniteParameterAt_hasDeriv hρ N hT L a σ j
    exact (hd.hasDerivAt (Icc_mem_nhds hrT.1 hrT.2)).hasDerivWithinAt
  have hh := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hFc.continuousOn
    hright (hfc.intervalIntegrable (μ:=volume) 0 t)
  simpa only [hZ,sub_zero] using hh.symm

end CompositionalNetwork.CLT
