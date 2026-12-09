import CompositionalNetwork.CLT.NonnegativeMomentClosure
import CompositionalNetwork.CLT.IndependentReadout

/-! For independent copies, a uniform fourth-moment bound suffices for
convergence of the actual squared-norm expectation under weak convergence. -/
namespace CompositionalNetwork
open Filter MeasureTheory
open scoped ENNReal NNReal Topology

variable {E : Type*} [NormedAddCommGroup E]

def squaredPredictionDifference (x : E × E) : ℝ≥0 := ‖x.1 - x.2‖₊ ^ 2

theorem continuous_squaredPredictionDifference :
    Continuous (squaredPredictionDifference (E:=E)) :=
  ((continuous_fst.sub continuous_snd).nnnorm).pow 2

private theorem prediction_nn_fourth_le (x y : E) :
    ‖x-y‖₊^4 ≤ 8 * (‖x‖₊^4 + ‖y‖₊^4) := by
  calc
    ‖x-y‖₊^4 ≤ (‖x‖₊+‖y‖₊)^4 := by gcongr; exact nnnorm_sub_le _ _
    _ ≤ _ := by
      have hx : (0 : ℝ≥0) ≤ ‖x‖₊ := bot_le
      have hy : (0 : ℝ≥0) ≤ ‖y‖₊ := bot_le
      convert add_pow_le hx hy 4 using 1
      norm_num

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem squaredPredictionDifference_square_integral_le
    (Q : ProbabilityMeasure E) (C : ℝ≥0)
    (hQ : (∫⁻ x : E, (‖x‖₊ : ℝ≥0∞)^4 ∂(Q : Measure E)) ≤ ↑C) :
    (∫⁻ a : ℝ≥0, (a : ℝ≥0∞)^2 ∂((Q.prod Q).map
      continuous_squaredPredictionDifference.measurable.aemeasurable : Measure ℝ≥0))
     ≤ (16 * C : ℝ≥0) := by
  let f (x : E) : ℝ≥0∞ := (‖x‖₊ : ℝ≥0∞)^4
  have hf : Measurable f := by
    dsimp [f]
    simp only [← ENNReal.coe_pow]
    exact (ENNReal.continuous_coe.comp (continuous_nnnorm.pow 4)).measurable
  have hh : Measurable (fun x : ℝ≥0 => (x : ℝ≥0∞)^2) := by
    simp only [← ENNReal.coe_pow]
    exact (ENNReal.continuous_coe.comp (continuous_id.pow 2)).measurable
  have hfst :
      (∫⁻ x : E × E, f x.1 ∂(Q.prod Q : Measure (E × E))) =
        ∫⁻ x : E, f x ∂(Q : Measure E) := by
    rw [← lintegral_map hf measurable_fst, ProbabilityMeasure.toMeasure_prod,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd :
      (∫⁻ x : E × E, f x.2 ∂(Q.prod Q : Measure (E × E))) =
        ∫⁻ x : E, f x ∂(Q : Measure E) := by
    rw [← lintegral_map hf measurable_snd, ProbabilityMeasure.toMeasure_prod,
      Measure.map_snd_prod, measure_univ, one_smul]
  rw [ProbabilityMeasure.toMeasure_map, lintegral_map hh
    continuous_squaredPredictionDifference.measurable]
  calc
    (∫⁻ x : E × E, (squaredPredictionDifference x : ℝ≥0∞)^2 ∂(Q.prod Q : Measure (E × E))) ≤
        ∫⁻ x : E × E, (8 : ℝ≥0∞) * (f x.1 + f x.2) ∂(Q.prod Q : Measure (E × E)) := by
      apply lintegral_mono
      intro x
      have hk := ENNReal.coe_le_coe.mpr (prediction_nn_fourth_le x.1 x.2)
      simpa only [squaredPredictionDifference, f, ENNReal.coe_pow, ENNReal.coe_mul,
        ENNReal.coe_add, ENNReal.coe_ofNat, ←pow_mul] using hk
    _ = (8 : ℝ≥0∞) * ((∫⁻ x : E, f x ∂(Q : Measure E)) +
        ∫⁻ x : E, f x ∂(Q : Measure E)) := by
      have hf1 : Measurable (fun x : E × E => f x.1) := hf.comp measurable_fst
      have hf2 : Measurable (fun x : E × E => f x.2) := hf.comp measurable_snd
      rw [lintegral_const_mul _ (hf1.add hf2), lintegral_add_left hf1, hfst, hsnd]
    _ ≤ _ := by
      rw [ENNReal.coe_mul, ENNReal.coe_ofNat]
      calc
        _ ≤ (8 : ℝ≥0∞) * ((C : ℝ≥0∞) + C) := by gcongr
        _ = _ := by rw [mul_add, ←add_mul]; norm_num

theorem independent_prediction_second_moments
    (Q : ℕ → ProbabilityMeasure E) (ν : ProbabilityMeasure E)
    (hQ : Tendsto Q atTop (𝓝 ν)) (C : ℝ≥0)
    (hC : ∀ n, (∫⁻ x : E, (‖x‖₊ : ℝ≥0∞)^4 ∂(Q n : Measure E)) ≤ ↑C) :
    Tendsto (fun n => ∫⁻ x : E × E, (squaredPredictionDifference x : ℝ≥0∞)
      ∂((Q n).prod (Q n) : Measure (E × E))) atTop
      (𝓝 (∫⁻ x : E × E, (squaredPredictionDifference x : ℝ≥0∞)
        ∂(ν.prod ν : Measure (E × E)))) := by
  have h := independentReadout_weak_convergence hQ hQ continuous_squaredPredictionDifference
  have h' := tendsto_nonnegative_mean_of_uniform_square _ _ h (16 * C)
    (fun n => squaredPredictionDifference_square_integral_le (Q n) C (hC n))
  simpa only [ProbabilityMeasure.toMeasure_map,
    lintegral_map ENNReal.continuous_coe.measurable
      continuous_squaredPredictionDifference.measurable, Function.comp_apply] using h'

end CompositionalNetwork
