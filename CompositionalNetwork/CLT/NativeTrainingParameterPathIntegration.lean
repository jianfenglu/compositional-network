import CompositionalNetwork.CLT.NativeTrainingParameterPathCore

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

set_option maxHeartbeats 950000 in
omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X]
  [BorelSpace Z] [SecondCountableTopology Z] [ProperSpace Θ] [IsProbabilityMeasure ρ] in
private theorem nativeTraining_canonicalCoordinate_integrated
    (t : ℝ) (ht : t ∈ Icc 0 T) (j : Fin L) :
    m.point.profile hT (m.coeff.solve hT w).1 (continuumTimeClamp hT t) (layerDepth L j,a j) =
      ∫ r in 0..t, nativeCanonicalParameterVelocityAt m hT w L a (continuumTimeClamp hT r) j := by
  let τ : Icc (0:ℝ) T := ⟨t,ht⟩
  let x : Depth × Θ := (layerDepth L j,a j)
  let Y : ResponsePath T (ResponseStates (ForwardDataHilbert ρ) (AdjointDataHilbert ρ)) :=
    (m.coeff.solve hT w).1
  let P : ResponsePath T (BoundedContinuousFunction (Depth × Θ) Θ) := m.point.profileRhs hT Y
  have hEqual : continuumTimeClamp hT t=τ := Subtype.ext (coe_continuumTimeClamp hT ht)
  have h₁ := congrArg (fun b : ResponsePath T (BoundedContinuousFunction (Depth × Θ) Θ) =>
    b τ x) (m.point.profile_primitive hT Y)
  have h₂ := nativeEvaluateTimePath_primitive_apply hT P x τ
  rw [hEqual]
  unfold nativeCanonicalParameterVelocityAt nativeCanonicalParameterVelocityPath
  exact h₁.trans h₂

set_option maxHeartbeats 650000 in
include h hReg in
private theorem nativeTraining_coordinateError_integrated
    (t : ℝ) (ht : t ∈ Icc 0 T) (j : Fin L) :
    nativeTrainingParameterError hρ N m hT w L a t j =
      ∫ r in 0..t, nativeTrainingParameterErrorVelocity hρ N m hT w L a r j := by
  let f (u : ℝ) := nativeFiniteParameterVelocityAt hρ N L a (continuumTimeClamp hT u) j
  let g (u : ℝ) := nativeCanonicalParameterVelocityAt m hT w L a (continuumTimeClamp hT u) j
  have hfc : Continuous f :=
    (nativeTrainingParameterVelocity_continuous hρ h hReg N L a j).comp (continuous_continuumTimeClamp hT)
  have hgc : Continuous g :=
    (nativeCanonicalParameterVelocityPath m hT w L a j).continuous.comp (continuous_continuumTimeClamp hT)
  simp only [nativeTrainingParameterError_apply,nativeParameterErrorAt,
    nativeTrainingParameterErrorVelocity_apply,nativeParameterErrorVelocityAt]
  rw [intervalIntegral.integral_sub (hfc.intervalIntegrable (μ:=volume) 0 t)
    (hgc.intervalIntegrable (μ:=volume) 0 t),
    nativeTraining_rawCoordinate_integrated hρ h hReg N hT L a t ht j,
    nativeTraining_canonicalCoordinate_integrated m hT w L a t ht j]

include h hReg in
theorem nativeTraining_parameterError_integrated :
    let Q := nativeTrainingParameterError hρ N m hT w L a
    let U := nativeTrainingParameterErrorVelocity hρ N m hT w L a
    Continuous Q ∧ Continuous U ∧
    ∀ t ∈ Icc (0 : ℝ) T, ∀ j : Fin L, Q t j = ∫ r in 0..t, U r j := by
  exact ⟨nativeTrainingParameterError_continuous hρ N m hT w L a,
    nativeTrainingParameterErrorVelocity_continuous hρ h hReg N m hT w L a,
    nativeTraining_coordinateError_integrated hρ h hReg N m hT w L a⟩

end CompositionalNetwork.CLT

