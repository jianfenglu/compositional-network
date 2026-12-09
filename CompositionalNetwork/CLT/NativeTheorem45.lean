import CompositionalNetwork.CLT.NativeTrainingFunctionalCLTAssembly
import CompositionalNetwork.CLT.NativeTrainingLemma44
import CompositionalNetwork.CLT.ActualPhysicalForcingCovariance
import CompositionalNetwork.CLT.ActualPhysicalSamplingOrdinaryCovariance

/-! The final native Theorem 4.5 call to the exact Lemma 4.4
state/parameter error estimate, with no remaining separate convergence premise. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter PhysicalResponseModel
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
/-- The original jointly initialized and deterministically trained native
state paths (51), terminal law (52), and centered joint (G,H,Q) law. -/
theorem nativeTheorem45
    (m : PhysicalResponseModel T ρ φ μ₀ μ z p)
    (hT : 0 < T) (hMom : InitialPathMoment μ₀)
    (K₃ : ℝ≥0) (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (hZZ : ∀ q, ‖stateStatePartial φ q‖ ≤ (K : ℝ))
    (hZΘ : ∀ q, ‖parameterStatePartial φ q‖ ≤ (K : ℝ))
    (hΘΘ : ∀ q, ‖parameterParameterPartial φ q‖ ≤ (K : ℝ)) :
    ∃ (F : Icc (0:ℝ) T → Depth → Θ → SamplingProfileSpace ρ)
      (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
      (ν : ProbabilityMeasure (NativeForcingRectangle T ρ)),
      (∀ (t : Icc (0:ℝ) T) s a, ∃
        (hZ : MemLp (forwardSamplingProfile φ (μ t) (z t) (m.G t) s a) 2 (ρ.map Prod.fst))
        (hP : MemLp (adjointSamplingProfile φ (μ t) (z t) (p t) (m.G t) s a) 2 ρ),
        F t s a = jointSamplingProfile ρ φ (μ t) (z t) (p t) (m.G t) s a hZ hP) ∧
      Tendsto (fun n => initializedPhysicalSamplingPathProbability hT.le μ₀ F hF (samplingWidth n))
        atTop (𝓝 ν) ∧
      CenteredGaussianDualCharacteristic (ν : Measure (NativeForcingRectangle T ρ)) ∧
      PhysicalForcingCovarianceCertificate (ν : Measure (NativeForcingRectangle T ρ)) μ₀ F ∧
      (∀ (t u : Icc (0:ℝ) T) (s r : Depth) (e f : SamplingProfileSpace ρ),
        (∫ w : NativeForcingRectangle T ρ, ⟪w (t,s),e⟫_ℝ*⟪w (u,r),f⟫_ℝ
          ∂(ν : Measure (NativeForcingRectangle T ρ))) =
          ∫ x in (0:ℝ)..min (s:ℝ) (r:ℝ), samplingCovarianceDensity μ₀ F t u e f x) ∧
      Tendsto (fun n => nativeTrainingStateRectanglesLaw hρ h hReg N (samplingWidth n)) atTop
        (𝓝 (ν.map (m.stateRectanglesOfSamplingCLM hT.le).continuous.measurable.aemeasurable)) ∧
      Tendsto (fun n => nativeTerminalPredictionPathLaw hρ h hReg N (samplingWidth n)) atTop
        (𝓝 (ν.map (m.terminalForwardOfSamplingCLM hT.le).continuous.measurable.aemeasurable)) ∧
      CenteredGaussianDualCharacteristic (Measure.map ((physicalJointRectangularResponseCLM T ρ μ₀).comp
        (m.solveSamplingRectangleCLM hT.le)) (ν : Measure (NativeForcingRectangle T ρ))) ∧
      CenteredGaussianDualCharacteristic (Measure.map (m.terminalForwardOfSamplingCLM hT.le)
        (ν : Measure (NativeForcingRectangle T ρ))) := by
  obtain ⟨F,hFc,hF,hTail⟩ := nativeTraining_lemma44 hρ h hReg N m hT hMom K₃ h₃ hK₃
    hZZ hZΘ hΘΘ
  let W (n : ℕ) (a : Fin (samplingWidth n) → Θ) :=
    physicalForcingOfSamplingPath (initializedPhysicalSamplingPath hT.le (samplingWidth n) F hFc a)
  let B (n : ℕ) (a : Fin (samplingWidth n) → Θ) :=
    nativeTrainingJointErrorSup hρ h hReg N m hT.le (W n a) (samplingWidth n) a
  have hB (n : ℕ) (a : Fin (samplingWidth n) → Θ) (t : Icc (0:ℝ) T) (s : Depth) :
      let L := samplingWidth n
      let w := initializedPhysicalSamplingPath hT.le L F hFc a
      let g := m.stateRectanglesOfSamplingCLM hT.le w
      ENNReal.ofReal
        (‖nativeTrainingForwardPath hρ h hReg N L a (t,s)-g.1 (t,s)‖ +
         ‖nativeTrainingAdjointPath hρ h hReg N L a (t,s)-g.2 (t,s)‖) ≤ B n a := by
    dsimp only
    let g := (m.coeff.solve hT.le (W n a)).1
    change ENNReal.ofReal
      (‖nativeTrainingForwardPath hρ h hReg N (samplingWidth n) a (t,s)-(g t).1 s‖+
       ‖nativeTrainingAdjointPath hρ h hReg N (samplingWidth n) a (t,s)-(g t).2 s‖) ≤ _
    unfold B nativeTrainingJointErrorSup
    apply le_iSup_of_le t
    apply le_iSup_of_le s
    apply ENNReal.ofReal_le_ofReal
    exact le_add_of_nonneg_right (by unfold layerRMS; positivity)
  obtain ⟨ν,hν,hGauss,hStates,hTerminal,hJoint,hTerminalG⟩ :=
    nativeTrainingFunctionalCLT_from_sameLabel_comparison hρ h hReg N m hT.le hMom F hFc hF B hB hTail
  have hCert := actual_physicalSamplingLimit_covarianceCertificate hT.le hρ hReg hMom h
    m.G m.characteristic_zero m.characteristic_deriv F hFc hF ν hν
  have hCov (t u : Icc (0:ℝ) T) (s r : Depth) (e f : SamplingProfileSpace ρ) :=
    (actual_physicalSamplingLimit_ordinary_covariance hT.le hρ hReg hMom h
      m.G m.characteristic_zero m.characteristic_deriv F hFc hF ν hν t u s r e f).2
  exact ⟨F,hFc,ν,hF,hν,hGauss,hCert,hCov,hStates,hTerminal,hJoint,hTerminalG⟩

set_option maxSynthPendingDepth 3 in
set_option maxRecDepth 4096 in
/-- Neither the actual finite family nor the coefficient model is an
additional assumption: both are constructed from the original data,
regularity and verified continuum solution. -/
theorem nativeTheorem45_exists_models
    (hT : 0 < T) (hMom : InitialPathMoment μ₀)
    (K₃ : ℝ≥0) (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (hZZ : ∀ q, ‖stateStatePartial φ q‖ ≤ (K : ℝ))
    (hZΘ : ∀ q, ‖parameterStatePartial φ q‖ ≤ (K : ℝ))
    (hΘΘ : ∀ q, ‖parameterParameterPartial φ q‖ ≤ (K : ℝ)) :
    ∃ (N : NativeFluctuationFamily T ρ hρ V φ (hReg.smooth.of_le (by decide)) z p)
      (m : PhysicalResponseModel T ρ φ μ₀ μ z p),
      ∃ (F : Icc (0:ℝ) T → Depth → Θ → SamplingProfileSpace ρ)
        (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
        (ν : ProbabilityMeasure (NativeForcingRectangle T ρ)),
        (∀ (t : Icc (0:ℝ) T) s a, ∃
          (hZ : MemLp (forwardSamplingProfile φ (μ t) (z t) (m.G t) s a) 2 (ρ.map Prod.fst))
          (hP : MemLp (adjointSamplingProfile φ (μ t) (z t) (p t) (m.G t) s a) 2 ρ),
          F t s a = jointSamplingProfile ρ φ (μ t) (z t) (p t) (m.G t) s a hZ hP) ∧
        Tendsto (fun n => initializedPhysicalSamplingPathProbability hT.le μ₀ F hF (samplingWidth n))
          atTop (𝓝 ν) ∧
        CenteredGaussianDualCharacteristic (ν : Measure (NativeForcingRectangle T ρ)) ∧
        PhysicalForcingCovarianceCertificate (ν : Measure (NativeForcingRectangle T ρ)) μ₀ F ∧
        (∀ (t u : Icc (0:ℝ) T) (s r : Depth) (e f : SamplingProfileSpace ρ),
          (∫ w : NativeForcingRectangle T ρ, ⟪w (t,s),e⟫_ℝ*⟪w (u,r),f⟫_ℝ
            ∂(ν : Measure (NativeForcingRectangle T ρ))) =
            ∫ x in (0:ℝ)..min (s:ℝ) (r:ℝ), samplingCovarianceDensity μ₀ F t u e f x) ∧
        Tendsto (fun n => nativeTrainingStateRectanglesLaw hρ h hReg N (samplingWidth n)) atTop
          (𝓝 (ν.map (m.stateRectanglesOfSamplingCLM hT.le).continuous.measurable.aemeasurable)) ∧
        Tendsto (fun n => nativeTerminalPredictionPathLaw hρ h hReg N (samplingWidth n)) atTop
          (𝓝 (ν.map (m.terminalForwardOfSamplingCLM hT.le).continuous.measurable.aemeasurable)) ∧
        CenteredGaussianDualCharacteristic (Measure.map ((physicalJointRectangularResponseCLM T ρ μ₀).comp
          (m.solveSamplingRectangleCLM hT.le)) (ν : Measure (NativeForcingRectangle T ρ))) ∧
        CenteredGaussianDualCharacteristic (Measure.map (m.terminalForwardOfSamplingCLM hT.le)
          (ν : Measure (NativeForcingRectangle T ρ))) := by

  obtain ⟨N⟩ := exists_nativeFluctuationFamily hT.le hρ hReg h
  obtain ⟨m⟩ := exists_physicalResponseModel hT.le hρ hMom h K K₃ hReg h₃ hK₃ hZZ hZΘ hΘΘ
  exact ⟨N,m,nativeTheorem45 hρ h hReg N m hT hMom K₃ h₃ hK₃ hZZ hZΘ hΘΘ⟩

end CompositionalNetwork.CLT
