import CompositionalNetwork.CLT.PredictionCovarianceTrace
import CompositionalNetwork.CLT.PredictionSecondMoment
import CompositionalNetwork.CLT.PredictionGaussianDifference

/-! Combined fixed-time moment and covariance-trace consequence of the
centered weak output limit. The trained-network weak convergence remains
a separate input to this result. -/
namespace CompositionalNetwork.CLT
open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal InnerProductSpace

variable {V E ι : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [SecondCountableTopology V] in
/-- The fixed-time independent-copy prediction variance limit has the
literal trace of the centered limit readout covariance. A continuous
linear readout is the endpoint evaluation on the trained path. -/
theorem independent_prediction_readout_trace
    (Q : ℕ → ProbabilityMeasure V) (ν : ProbabilityMeasure V)
    (hQ : Tendsto Q atTop (𝓝 ν))
    (hν : CenteredGaussianDualCharacteristic (ν : Measure V))
    (A : V →L[ℝ] E) (b : HilbertBasis ι ℝ E) (C : ℝ≥0)
    (hC : ∀ n, (∫⁻ x : E, (‖x‖₊ : ℝ≥0∞)^4
      ∂((Q n).map A.continuous.measurable.aemeasurable : Measure E)) ≤ ↑C) :
    let R := fun n => (Q n).map A.continuous.measurable.aemeasurable
    let μ := ν.map A.continuous.measurable.aemeasurable
    let tr := ∑' i, ⟪covarianceOperator (μ : Measure E) (b i),b i⟫_ℝ
    Tendsto (fun n => ∫ xy : E × E, ‖xy.1-xy.2‖^2
      ∂((R n).prod (R n) : Measure (E × E))) atTop (𝓝 (2 * tr)) ∧
    (∫ x : E, ‖x‖^2 ∂(μ : Measure E)) = tr ∧
    (∀ x y : E, ⟪covarianceOperator (μ : Measure E) x,y⟫_ℝ =
      covarianceBilin (μ : Measure E) x y) := by
  dsimp only
  let R := fun n => (Q n).map A.continuous.measurable.aemeasurable
  let μ := ν.map A.continuous.measurable.aemeasurable
  have hR : Tendsto R atTop (𝓝 μ) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous Q ν hQ A.continuous
  have hμ : CenteredGaussianDualCharacteristic (μ : Measure E) := hν.map A
  have h₂ := predictionWeakLimit_memLp_two R μ hR C hC
  have hMean := prediction_bochnerMean_eq_zero_of_neg (μ : Measure E)
    (centeredGaussianDual_map_neg (μ : Measure E) hμ)
  have hTr := covarianceOperator_trace_eq_secondMoment (μ : Measure E) h₂ b
  refine ⟨?_,hTr.symm,centered_covarianceOperator_inner_eq_covarianceBilin (μ : Measure E) h₂ hMean⟩
  rw [hTr]
  exact independent_prediction_secondMoment_real R μ hR C hC hMean

end CompositionalNetwork.CLT
