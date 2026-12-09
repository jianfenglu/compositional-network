import CompositionalNetwork.CLT.NativeTheorem45
import CompositionalNetwork.CLT.NativeLossFluctuation
import CompositionalNetwork.CLT.NativePredictionVariability

/-! The native trained CLT immediately yields the publication's public
population-loss and independent-initialization consequences, without
postulating a terminal limit a second time. -/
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
  {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
  {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
  (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
  {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
  (N : NativeFluctuationFamily T ρ hρ V φ (hReg.smooth.of_le (by decide)) z p)


local instance nativeTheorem45ConsequencesLocal1 : MeasurableSpace (NativeForcingRectangle T ρ) := borel _
local instance nativeTheorem45ConsequencesLocal2 : BorelSpace (NativeForcingRectangle T ρ) := ⟨rfl⟩
local instance nativeTheorem45ConsequencesLocal3 : MeasurableSpace (ResponsePath T (ForwardDataHilbert ρ)) := borel _
local instance nativeTheorem45ConsequencesLocal4 : BorelSpace (ResponsePath T (ForwardDataHilbert ρ)) := ⟨rfl⟩
local instance nativeTheorem45ConsequencesLocal5 : MeasurableSpace (ForwardDataHilbert ρ) := borel _
local instance nativeTheorem45ConsequencesLocal6 : BorelSpace (ForwardDataHilbert ρ) := ⟨rfl⟩
local instance nativeTheorem45ConsequencesLocal7 : SecondCountableTopology (ForwardDataHilbert ρ) := forwardDataHilbert_secondCountable ρ
local instance nativeTheorem45ConsequencesLocal8 : MeasurableSpace (ResponsePath T ℝ) := borel _
local instance nativeTheorem45ConsequencesLocal9 : BorelSpace (ResponsePath T ℝ) := ⟨rfl⟩

set_option maxSynthPendingDepth 3 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
/-- Corollary 4.6, Remark 4.7 and Corollary 4.8 under one
terminal limit from the actual trained functional CLT. -/
theorem nativeTheorem45_terminalConsequences
    (m : PhysicalResponseModel T ρ φ μ₀ μ z p)
    (hT : 0 < T) (hMom : InitialPathMoment μ₀)
    (K₃ : ℝ≥0) (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (hZZ : ∀ q, ‖stateStatePartial φ q‖ ≤ (K : ℝ))
    (hZΘ : ∀ q, ‖parameterStatePartial φ q‖ ≤ (K : ℝ))
    (hΘΘ : ∀ q, ‖parameterParameterPartial φ q‖ ≤ (K : ℝ)) :
    ∃ (ν : ProbabilityMeasure (NativeForcingRectangle T ρ)),
      let Q := ν.map (m.terminalForwardOfSamplingCLM hT.le).continuous.measurable.aemeasurable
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
          (∀ x y : H, ⟪covarianceOperator μt x,y⟫_ℝ = covarianceBilin μt x y) ) := by
  obtain ⟨F,hF,ν,hActual,hW,hWG,hCov,hOrd,hState,hTerminal,hJoint,hGaussian⟩ :=
    nativeTheorem45 hρ h hReg N m hT hMom K₃ h₃ hK₃ hZZ hZΘ hΘΘ
  let Q := ν.map (m.terminalForwardOfSamplingCLM hT.le).continuous.measurable.aemeasurable
  refine ⟨ν,nativeCorollary46_of_terminalLimit hρ h hReg N Q hTerminal hGaussian,?_,?_⟩
  · intro t h0
    exact nativeRemark47_of_terminalLimit hρ h hReg N Q hTerminal t h0
  · exact nativeCorollary48_of_forwardTerminalLimit hρ h hReg N hT.le hMom Q hTerminal hGaussian

end CompositionalNetwork.CLT
