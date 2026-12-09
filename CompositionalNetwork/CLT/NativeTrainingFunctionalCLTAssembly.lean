import CompositionalNetwork.CLT.NativeTrainingWeakTransfer
import CompositionalNetwork.CLT.ActualPhysicalGaussianPath

/-! Native assembly of Theorem 4.5 from the exact C.12 comparison event.
The forcing and response laws are deduced on the same physical F,
rather than imposed as a separate weak/Gaussian premise. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter TopologicalSpace PhysicalResponseModel
open scoped Topology ENNReal NNReal InnerProductSpace

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] [ProperSpace Θ]
  [MeasurableSpace (Z →L[ℝ] Z)] [BorelSpace (Z →L[ℝ] Z)] [SecondCountableTopology (Z →L[ℝ] Z)]
  {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
  {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
  (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
  {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
  (N : NativeFluctuationFamily T ρ hρ V φ (hReg.smooth.of_le (by decide)) z p)


local instance : MeasurableSpace (NativeStateRectangles T ρ) := borel _
local instance : BorelSpace (NativeStateRectangles T ρ) := ⟨rfl⟩
local instance : MeasurableSpace (NativeForcingRectangle T ρ) := borel _
local instance : BorelSpace (NativeForcingRectangle T ρ) := ⟨rfl⟩
local instance : MeasurableSpace (ResponsePath T (ForwardDataHilbert ρ)) := borel _
local instance : BorelSpace (ResponsePath T (ForwardDataHilbert ρ)) := ⟨rfl⟩
local instance : MeasurableSpace (PhysicalJointRectangularResponse T ρ μ₀) := borel _

set_option maxSynthPendingDepth 3 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
/-- The state and terminal weak limits are of Theorem 4.5, and the
joint (G,H,Q) response law is centered Gaussian. The only dynamical
input not handled here is the comparison envelope's small-tail statement. -/
theorem nativeTrainingFunctionalCLT_from_sameLabel_comparison
    (m : PhysicalResponseModel T ρ φ μ₀ μ z p) (hT : 0 ≤ T) (hMom : InitialPathMoment μ₀)
    (F : Icc (0:ℝ) T → Depth → Θ → SamplingProfileSpace ρ)
    (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    (hActual : ∀ (t : Icc (0:ℝ) T) s a, ∃
      (hZ : MemLp (forwardSamplingProfile φ (μ t) (z t) (m.G t) s a) 2 (ρ.map Prod.fst))
      (hP : MemLp (adjointSamplingProfile φ (μ t) (z t) (p t) (m.G t) s a) 2 ρ),
      F t s a = jointSamplingProfile ρ φ (μ t) (z t) (p t) (m.G t) s a hZ hP)
    (B : ∀ n, (Fin (samplingWidth n) → Θ) → ℝ≥0∞)
    (hB : ∀ n a (t : Icc (0:ℝ) T) (s : Depth), let L := samplingWidth n
      let w := initializedPhysicalSamplingPath hT L F hF a
      let g := m.stateRectanglesOfSamplingCLM hT w
      ENNReal.ofReal
        (‖nativeTrainingForwardPath hρ h hReg N L a (t,s)-g.1 (t,s)‖ +
         ‖nativeTrainingAdjointPath hρ h hReg N L a (t,s)-g.2 (t,s)‖) ≤ B n a)
    (hTail : ∀ ε > (0:ℝ), Tendsto
      (fun n => independentInitializationLaw (samplingWidth n) μ₀ {a | ENNReal.ofReal ε ≤ B n a})
      atTop (𝓝 0)) :
    ∃ ν : ProbabilityMeasure (NativeForcingRectangle T ρ),
      Tendsto (fun n => initializedPhysicalSamplingPathProbability hT μ₀ F hF (samplingWidth n))
        atTop (𝓝 ν) ∧
      CenteredGaussianDualCharacteristic (ν : Measure (NativeForcingRectangle T ρ)) ∧
      Tendsto (fun n => nativeTrainingStateRectanglesLaw hρ h hReg N (samplingWidth n)) atTop
        (𝓝 (ν.map (m.stateRectanglesOfSamplingCLM hT).continuous.measurable.aemeasurable)) ∧
      Tendsto (fun n => nativeTerminalPredictionPathLaw hρ h hReg N (samplingWidth n)) atTop
        (𝓝 (ν.map (m.terminalForwardOfSamplingCLM hT).continuous.measurable.aemeasurable)) ∧
      CenteredGaussianDualCharacteristic (Measure.map ((physicalJointRectangularResponseCLM T ρ μ₀).comp
        (m.solveSamplingRectangleCLM hT)) (ν : Measure (NativeForcingRectangle T ρ))) ∧
      CenteredGaussianDualCharacteristic (Measure.map (m.terminalForwardOfSamplingCLM hT)
        (ν : Measure (NativeForcingRectangle T ρ))) := by
  let H := SamplingProfileSpace ρ
  let P := NativeForcingRectangle T ρ
  let S := C(SamplingSquare,H)
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  letI : SecondCountableTopology H := samplingProfileSpace_secondCountable ρ
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  letI : MeasurableSpace (PhysicalResponse T ρ μ₀) := borel _
  letI : BorelSpace (PhysicalResponse T ρ μ₀) := ⟨rfl⟩
  letI : BorelSpace (PhysicalJointRectangularResponse T ρ μ₀) := ⟨rfl⟩
  obtain ⟨F₀,M,hM,hF₀,_,hB₀,hZ⟩ :=
    exists_centeredJointSamplingProfile_of_actualCharacteristic hT hρ hReg h m.G
      m.characteristic_zero m.characteristic_deriv hMom
  have hEq : F = F₀ := by
    funext t s a
    obtain ⟨_,_,h₁⟩ := hActual t s a
    obtain ⟨_,_,h₂⟩ := hF₀ t s a
    exact h₁.trans h₂.symm
  have hBF : ∀ t s a, ‖F t s a‖ ≤ M := hEq ▸ hB₀
  have hZF (t : Icc (0:ℝ) T) (s : Depth) :
      (∫ a, F t s a ∂depthMarginal μ₀ s) = 0 := hEq ▸ hZ t s
  have hCont (t : Icc (0:ℝ) T) (s : Depth) : Continuous (F t s) := hF.comp
    (continuous_const.prodMk continuous_id : Continuous (fun a : Θ => ((t,s),a)))
  have hC (t : Icc (0:ℝ) T) (s : Depth) (v : H) :
      (∫ a, ⟪F t s a,v⟫_ℝ ∂depthMarginal μ₀ s) = 0 := by
    have hInt : Integrable (F t s) (depthMarginal μ₀ s) :=
      Integrable.of_bound (hCont t s).aestronglyMeasurable M (Eventually.of_forall (hBF t s))
    calc
      _ = ∫ a, ⟪v,F t s a⟫_ℝ ∂depthMarginal μ₀ s :=
        integral_congr_ae (Eventually.of_forall fun a => real_inner_comm _ _)
      _ = ⟪v,∫ a, F t s a ∂depthMarginal μ₀ s⟫_ℝ := integral_inner hInt v
      _ = _ := by rw [hZF t s,inner_zero_right]
  obtain ⟨D,hD,hLip⟩ := actual_jointSamplingProfile_time_depth_label_modulus hT hρ hReg hMom h
    m.G m.characteristic_zero m.characteristic_deriv F hActual
  obtain ⟨ν₀,hν₀,_⟩ := initializedSamplingPath_tendsto_gaussian_characteristics
    hT μ₀ hMom F hF hM hD hBF hCont hC hLip
  let ν : ProbabilityMeasure P := ν₀.map
    (continuous_samplingPathAtPhysicalTime hT).measurable.aemeasurable
  have hn : Tendsto (fun n => initializedPhysicalSamplingPathProbability hT μ₀ F hF (samplingWidth n))
      atTop (𝓝 ν) := initializedPhysicalSamplingPath_tendsto hT μ₀ F hF ν₀ hν₀
  have hg : CenteredGaussianDualCharacteristic (ν : Measure P) :=
    physicalSamplingPath_centeredGaussianDual_of_tendsto hT μ₀ F hF hM hBF hC ν hn
  obtain ⟨hState,hTerminal⟩ := nativeTrainingFunctionalCLT_of_sameLabel_error hρ h hReg N m hT
    F hF ν hn B hB hTail
  obtain ⟨_,hJoint,hTerminalG⟩ := gaussianPhysicalResponse_and_terminalForward m hT (ν : Measure P) hg
  exact ⟨ν,hn,hg,hState,hTerminal,hJoint,hTerminalG⟩

end CompositionalNetwork.CLT
