import CompositionalNetwork.CLT.NativeTrainingParameterVelocityRow
import CompositionalNetwork.CLT.NativeTrainingDataContinuity

/-! Deterministic part of actual Lemma 4.4 once the genuine five
weighted scalars and genuine native fourth-moment sizes are bounded
at the same initialization. Every operator accrued is a static
physical multiplier or the original canonical response. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory PhysicalResponseModel
open scoped ENNReal NNReal Interval BigOperators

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

noncomputable def nativeTrainingForwardError
    (hT : 0 ≤ T) (w : PhysicalForcing T ρ) (L : ℕ+) (a : Fin L → Θ)
    (u : ℝ) (i : Fin (L.val+1)) : ForwardDataHilbert ρ :=
  let t := continuumTimeClamp hT u
  nativeTrainingForwardClass hρ h hReg N t L a i-
    (((m.coeff.solve hT w).1 t).1 (nativeLayerGridDepth L i))

noncomputable def nativeTrainingAdjointError
    (hT : 0 ≤ T) (w : PhysicalForcing T ρ) (L : ℕ+) (a : Fin L → Θ)
    (u : ℝ) (i : Fin (L.val+1)) : AdjointDataHilbert ρ :=
  let t := continuumTimeClamp hT u
  nativeTrainingAdjointClass hρ h hReg N t L a i-
    (((m.coeff.solve hT w).1 t).2 (nativeLayerGridDepth L i))

set_option maxHeartbeats 500000 in
theorem nativeTrainingForwardError_continuous (hT : 0 ≤ T) (w : PhysicalForcing T ρ)
    (L : ℕ+) (a : Fin L → Θ) (i : Fin (L.val+1)) :
    Continuous (fun t => nativeTrainingForwardError hρ h hReg N m hT w L a t i) := by
  let Y := m.coeff.solve hT w
  let r := nativeLayerGridDepth L i
  have F0 := (nativeTrainingDataClasses_continuous hρ h hReg N L a i).1
  have F1 : Continuous (fun τ : Icc (0:ℝ) T => (Y.1 τ).1 r) :=
    (ContinuousMap.evalCLM ℝ r).continuous.comp (continuous_fst.comp Y.1.continuous)
  exact (F0.sub F1).comp (continuous_continuumTimeClamp hT)

set_option maxHeartbeats 500000 in
theorem nativeTrainingAdjointError_continuous (hT : 0 ≤ T) (w : PhysicalForcing T ρ)
    (L : ℕ+) (a : Fin L → Θ) (i : Fin (L.val+1)) :
    Continuous (fun t => nativeTrainingAdjointError hρ h hReg N m hT w L a t i) := by
  let Y := m.coeff.solve hT w
  let r := nativeLayerGridDepth L i
  have F0 := (nativeTrainingDataClasses_continuous hρ h hReg N L a i).2
  have F1 : Continuous (fun τ : Icc (0:ℝ) T => (Y.1 τ).2 r) :=
    (ContinuousMap.evalCLM ℝ r).continuous.comp (continuous_snd.comp Y.1.continuous)
  exact (F0.sub F1).comp (continuous_continuumTimeClamp hT)

noncomputable def nativeTrainingFullParameterRemainder
    (hT : 0 ≤ T) (w : PhysicalForcing T ρ) (L : ℕ+) (a : Fin L → Θ)
    (Fbar : Icc (0:ℝ) T → Depth × Θ → (ForwardDataHilbert ρ × AdjointDataHilbert ρ) →L[ℝ] Θ)
    (t : ℝ) : PiLp 2 (fun _ : Fin L => Θ) :=
  let c := continuumTimeClamp hT
  let Y := m.coeff.solve hT w
  WithLp.toLp 2 (fun j =>
    let s := layerDepth L j
    let r := nativeLayerGridDepth L j.succ
    let pHat := (Y.1 (c t)).2
    Fbar (c t) (s,a j) (0,pHat r-pHat s)+nativeTrainingParameterRemainder hρ N m (c t) L a j)

end CompositionalNetwork.CLT
