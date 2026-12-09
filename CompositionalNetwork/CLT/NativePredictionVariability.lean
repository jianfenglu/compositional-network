import CompositionalNetwork.CLT.NativePredictionPathLaw
import CompositionalNetwork.CLT.PredictionReadoutTrace
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Native Corollary 4.8 consequences of the forward terminal marginal
of Theorem 4.5. The weak convergence and Gaussian identification of that
marginal remain explicit input until the full functional limit is linked. -/
namespace CompositionalNetwork.CLT
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal InnerProductSpace Topology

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

local instance nativePredictionVariabilityLocal1 : MeasurableSpace (ForwardDataHilbert ρ) := borel _
local instance nativePredictionVariabilityLocal2 : BorelSpace (ForwardDataHilbert ρ) := ⟨rfl⟩
local instance nativePredictionVariabilityLocal3 : MeasurableSpace (ResponsePath T (ForwardDataHilbert ρ)) := borel _
local instance nativePredictionVariabilityLocal4 : BorelSpace (ResponsePath T (ForwardDataHilbert ρ)) := ⟨rfl⟩
local instance nativePredictionVariabilityLocal5 : SecondCountableTopology (ForwardDataHilbert ρ) := forwardDataHilbert_secondCountable ρ

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4096 in
/-- At genuine independent initializations: the path difference tends to
the square-root-two Gaussian law, and the original width multiplied by
the mean squared unscaled output discrepancy tends to the true trace.
The exact forward terminal conclusion of Theorem 4.5 is the input. -/
theorem nativeCorollary48_of_forwardTerminalLimit
    (hT : 0 ≤ T) (hMom : InitialPathMoment μ₀)
    (ν : ProbabilityMeasure (ResponsePath T (ForwardDataHilbert ρ)))
    (hQ : Tendsto (fun n => nativeTerminalPredictionPathLaw hρ h hReg N (samplingWidth n))
      atTop (𝓝 ν))
    (hν : CenteredGaussianDualCharacteristic (ν : Measure (ResponsePath T (ForwardDataHilbert ρ)))) :
    let H := ForwardDataHilbert ρ
    let P := ResponsePath T H
    let Q := fun n => nativeTerminalPredictionPathLaw hρ h hReg N (samplingWidth n)
    let hm := (continuous_fst.sub continuous_snd :
      Continuous (fun xy : P × P => xy.1 - xy.2)).measurable
    let hs := (continuous_const.smul continuous_id :
      Continuous (fun x : P => Real.sqrt 2 • x)).measurable
    Tendsto (fun n => ((Q n).prod (Q n)).map hm.aemeasurable) atTop (𝓝 (ν.map hs.aemeasurable)) ∧
    ∀ (t : Icc (0:ℝ) T) (b : HilbertBasis ι ℝ H),
      let μt := Measure.map (fun f : P => f t) (ν : Measure P)
      let tr := ∑' i, ⟪covarianceOperator μt (b i), b i⟫_ℝ
      Tendsto (fun n =>
        let L := samplingWidth n
        let μL := independentInitializationLaw L μ₀
        (L.val:ℝ) * ∫ ab : (Fin L → Θ) × (Fin L → Θ),
          ‖nativeTerminalPredictionDifference hρ h hReg N L t ab‖^2 ∂μL.prod μL)
        atTop (𝓝 (2*tr)) ∧
      (∫ x : H, ‖x‖^2 ∂μt) = tr ∧
      (∀ x y : H, ⟪covarianceOperator μt x,y⟫_ℝ = covarianceBilin μt x y) := by
  dsimp only
  let H := ForwardDataHilbert ρ
  let P := ResponsePath T H
  let Q := fun n => nativeTerminalPredictionPathLaw hρ h hReg N (samplingWidth n)
  refine ⟨independent_prediction_difference_weak Q ν hQ hν,?_⟩
  intro t b
  let A : P →L[ℝ] H := ContinuousMap.evalCLM ℝ t
  obtain ⟨C,hC⟩ := nativeTerminalPredictionPathLaw_eval_uniform_fourthMoment hρ h hReg N hT hMom
  obtain ⟨hVar,hTr,hCov⟩ := independent_prediction_readout_trace Q ν hQ hν A b C
    (fun n => hC (samplingWidth n) t)
  refine ⟨?_,hTr,hCov⟩
  have hMean (n : ℕ) :
      (∫ xy : H × H, ‖xy.1-xy.2‖^2
        ∂(((Q n).map A.continuous.measurable.aemeasurable).prod
          ((Q n).map A.continuous.measurable.aemeasurable) : Measure (H × H))) =
        let L := samplingWidth n
        let μL := independentInitializationLaw L μ₀
        (L.val:ℝ) * ∫ ab : (Fin L → Θ) × (Fin L → Θ),
          ‖nativeTerminalPredictionDifference hρ h hReg N L t ab‖^2 ∂μL.prod μL := by
    rw [ProbabilityMeasure.toMeasure_prod,ProbabilityMeasure.toMeasure_map]
    exact nativeTerminalPredictionDifference_sampleMean_eq hρ h hReg N (samplingWidth n) t
  convert hVar using 1
  funext n
  exact (hMean n).symm

end CompositionalNetwork.CLT
