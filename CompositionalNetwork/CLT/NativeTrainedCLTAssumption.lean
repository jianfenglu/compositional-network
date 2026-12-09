import CompositionalNetwork.CLT.NativeTheorem45Consequences
import CompositionalNetwork.ContinuumWellPosedness

/-! Raw-assumption endpoint for the original trained CLT and its
loss and independent-initialization consequences on one common limit. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter ProbabilityTheory PhysicalResponseModel
open scoped Topology ENNReal NNReal InnerProductSpace

variable {X Z Θ ι : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] [ProperSpace Θ]
  [MeasurableSpace (Z →L[ℝ] Z)] [BorelSpace (Z →L[ℝ] Z)] [SecondCountableTopology (Z →L[ℝ] Z)]

variable {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ]
  {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]

local instance nativeTrainedCLTAssumptionLocal1 : MeasurableSpace (NativeStateRectangles T ρ) := borel _
local instance nativeTrainedCLTAssumptionLocal2 : BorelSpace (NativeStateRectangles T ρ) := ⟨rfl⟩
local instance nativeTrainedCLTAssumptionLocal3 : MeasurableSpace (NativeForcingRectangle T ρ) := borel _
local instance nativeTrainedCLTAssumptionLocal4 : BorelSpace (NativeForcingRectangle T ρ) := ⟨rfl⟩
local instance nativeTrainedCLTAssumptionLocal5 : MeasurableSpace (ResponsePath T (ForwardDataHilbert ρ)) := borel _
local instance nativeTrainedCLTAssumptionLocal6 : BorelSpace (ResponsePath T (ForwardDataHilbert ρ)) := ⟨rfl⟩
local instance nativeTrainedCLTAssumptionLocal7 : MeasurableSpace (PhysicalJointRectangularResponse T ρ μ₀) := borel _

local instance nativeTrainedCLTAssumptionLocal8 : MeasurableSpace (ForwardDataHilbert ρ) := borel _
local instance nativeTrainedCLTAssumptionLocal9 : BorelSpace (ForwardDataHilbert ρ) := ⟨rfl⟩
local instance nativeTrainedCLTAssumptionLocal10 : SecondCountableTopology (ForwardDataHilbert ρ) := forwardDataHilbert_secondCountable ρ
local instance nativeTrainedCLTAssumptionLocal11 : MeasurableSpace (ResponsePath T ℝ) := borel _
local instance nativeTrainedCLTAssumptionLocal12 : BorelSpace (ResponsePath T ℝ) := ⟨rfl⟩

set_option maxSynthPendingDepth 3 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
/-- Sections 4.3–4.4 from the literal summed second-derivative bound,
initial path moment and uniform third-derivative bound. The solution,
finite training family, physical response coefficients and their common
forcing and terminal law are constructed, not new premises. -/
theorem nativeTrainedCLT_of_paperAssumptions
    (hT : 0 < T) (hρ : IsCompact ρ.support)
    (hMom : InitialPathMoment μ₀)
    (h₃ : ContDiff ℝ 3 (Function.uncurry φ))
    (hThird : ∃ K₃ : ℝ≥0, JointThirdBound φ K₃)
    (hZero : ∀ a, φ 0 a = 0) {C : ℝ}
    (hBound : ∀ z a,
      ‖continuumStatePartial φ z a‖ +
      ‖continuumParameterPartial φ z a‖ +
      ‖fderiv ℝ (fun x => continuumStatePartial φ x a) z‖ +
      ‖fderiv ℝ (continuumStatePartial φ z) a‖ +
      ‖fderiv ℝ (continuumParameterPartial φ z) a‖ ≤ C) :
    let h₂ := h₃.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)
    let hReg := continuumResidualRegularity_of_jointPartialBound h₂ hZero hBound
    ∃ (μ : ℝ → Measure (ParameterPath Θ))
      (Ψ : ℝ → ParameterPath Θ → ParameterPath Θ)
      (z : ℝ → ℝ → X → Z) (p : ℝ → ℝ → X → Z → Z)
      (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p),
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
              (ν : Measure (NativeForcingRectangle T ρ))) ∧
            (let Q := ν.map (m.terminalForwardOfSamplingCLM hT.le).continuous.measurable.aemeasurable;
              (
                let r := continuumTerminalResidualPath hρ h hReg
                let L (n : ℕ) := samplingWidth n
                Tendsto (fun n => (nativeTerminalPredictionPathLaw hρ h hReg N (L n)).map
                  (continuous_cltScaledLossPath (terminalDataLift ρ) r (L n)).measurable.aemeasurable) atTop
                  (𝓝 (Q.map (continuous_cltLossObserver (terminalDataLift ρ) r).measurable.aemeasurable)) ∧
                CenteredGaussianDualCharacteristic (Measure.map
                  (cltLossObserver (terminalDataLift ρ) r) (Q : Measure (ResponsePath T (ForwardDataHilbert ρ)))) ∧
                (∀ (L : ℕ+) (a : Fin L → Θ) t,
                  cltScaledLossPath (terminalDataLift ρ) r L (nativeTerminalPredictionPath hρ h hReg N L a) t =
                    Real.sqrt (L.val:ℝ) *
                      (populationLoss ρ hρ L V φ (fun b => (hReg.state_lipschitz b).continuous) (N.trained L t a) -
                        continuumLoss ρ (z t))) ) ∧
              (∀ (t : Icc (0:ℝ) T) (_ : continuumLoss ρ (z t) = 0),
                let f (g : ResponsePath T (ForwardDataHilbert ρ)) := ‖g t‖^2/2
                let hF : Continuous f := ((continuous_eval_const t).norm.pow 2).div_const 2
                Tendsto (fun n => (nativeTerminalPredictionPathLaw hρ h hReg N (samplingWidth n)).map
                  hF.measurable.aemeasurable) atTop (𝓝 (Q.map hF.measurable.aemeasurable)) ∧
                  (∀ (L : ℕ+) (a : Fin L → Θ), (L.val:ℝ) *
                    populationLoss ρ hρ L V φ (fun b => (hReg.state_lipschitz b).continuous) (N.trained L t a) =
                      f (nativeTerminalPredictionPath hρ h hReg N L a)) ) ∧
              (
                let H := ForwardDataHilbert ρ
                let P := ResponsePath T H
                let Pn := fun n => nativeTerminalPredictionPathLaw hρ h hReg N (samplingWidth n)
                let hm := (continuous_fst.sub continuous_snd :
                  Continuous (fun xy : P × P => xy.1 - xy.2)).measurable
                let hs := (continuous_const.smul continuous_id :
                  Continuous (fun x : P => Real.sqrt 2 • x)).measurable
                Tendsto (fun n => ((Pn n).prod (Pn n)).map hm.aemeasurable) atTop (𝓝 (Q.map hs.aemeasurable)) ∧
                ∀ (t : Icc (0:ℝ) T) (b : HilbertBasis ι ℝ H),
                  let μt := Measure.map (fun f : P => f t) (Q : Measure P)
                  let tr := ∑' i, ⟪covarianceOperator μt (b i), b i⟫_ℝ
                  Tendsto (fun n =>
                    let L := samplingWidth n
                    let μL := independentInitializationLaw L μ₀
                    (L.val:ℝ) * ∫ ab : (Fin L → Θ) × (Fin L → Θ),
                      ‖nativeTerminalPredictionDifference hρ h hReg N L t ab‖^2 ∂μL.prod μL)
                    atTop (𝓝 (2*tr)) ∧
                  (∫ x : H, ‖x‖^2 ∂μt) = tr ∧
                  (∀ x y : H, ⟪covarianceOperator μt x,y⟫_ℝ = covarianceBilin μt x y) )) := by
  let h₂ : ContDiff ℝ 2 (Function.uncurry φ) := h₃.of_le (by decide)
  let hReg := continuumResidualRegularity_of_jointPartialBound h₂ hZero hBound
  let K := Real.toNNReal C
  obtain ⟨μ,Ψ,z,p,h⟩ :=
    finite_continuumPathLaw_exists_of_jointPartialBound ρ hρ V φ μ₀ h₂ hZero hBound hT.le
  obtain ⟨K₃,hK₃⟩ := hThird
  have hParts (a : Z × Θ) :
      ‖stateStatePartial φ a‖ ≤ (K : ℝ) ∧
      ‖parameterStatePartial φ a‖ ≤ (K : ℝ) ∧
      ‖parameterParameterPartial φ a‖ ≤ (K : ℝ) := by
    have hb : ‖continuumStatePartial φ a.1 a.2‖ +
          ‖continuumParameterPartial φ a.1 a.2‖ + ‖stateStatePartial φ a‖ +
          ‖parameterStatePartial φ a‖ + ‖parameterParameterPartial φ a‖ ≤ (K : ℝ) :=
      (hBound a.1 a.2).trans (Real.le_coe_toNNReal C)
    refine ⟨?_,?_,?_⟩ <;>
      linarith only [hb,norm_nonneg (continuumStatePartial φ a.1 a.2),
        norm_nonneg (continuumParameterPartial φ a.1 a.2),norm_nonneg (stateStatePartial φ a),
        norm_nonneg (parameterStatePartial φ a),norm_nonneg (parameterParameterPartial φ a)]
  obtain ⟨N,m,F,hF,ν,hActual,hForce,hWG,hCov,hOrd,hStates,hTerm,hJoint,hTermG⟩ :=
    nativeTheorem45_exists_models hρ h hReg hT hMom K₃ h₃ hK₃
      (fun a => (hParts a).1) (fun a => (hParts a).2.1) (fun a => (hParts a).2.2)
  let Q := ν.map (m.terminalForwardOfSamplingCLM hT.le).continuous.measurable.aemeasurable
  dsimp only
  refine ⟨μ,Ψ,z,p,h,N,m,F,hF,ν,hActual,hForce,hWG,hCov,hOrd,hStates,hTerm,hJoint,hTermG,?_⟩
  refine ⟨nativeCorollary46_of_terminalLimit hρ h hReg N Q hTerm hTermG,?_,?_⟩
  · intro t hZeroTime
    exact nativeRemark47_of_terminalLimit hρ h hReg N Q hTerm t hZeroTime
  · exact nativeCorollary48_of_forwardTerminalLimit hρ h hReg N hT.le hMom Q hTerm hTermG

end CompositionalNetwork.CLT
