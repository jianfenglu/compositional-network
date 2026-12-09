import CompositionalNetwork.CLT.WeightedInitializedMoment
import CompositionalNetwork.CLT.WeightedReadoutTimeTransfer

/-! Explicit fourth-moment to probability receiver for the exact
weighted error, with genuine integrability of the moment. -/
namespace CompositionalNetwork
open MeasureTheory
open scoped ENNReal

variable {Θ E H : Type*} [NormedAddCommGroup Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]

set_option maxHeartbeats 800000 in
/-- Continuity in the whole original draw also holds on the diagonal. -/
theorem continuous_weightedCenteredResponseError
    (L : ℕ+) (I : Finset (Fin L))
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (R : Fin L → Θ → E →L[ℝ] H) (M : ℝ)
    (hR : ∀ i v, Continuous (fun a => R i a v))
    (hB : ∀ i a, ‖R i a‖ ≤ M)
    (W : (Fin L → Θ) → E) (hW : Continuous W) :
    Continuous (weightedCenteredResponseError L I μ₀ R M hR hB W) := by
  unfold weightedCenteredResponseError
  apply continuous_const.smul
  apply continuous_finset_sum
  intro i hi
  simp only [ContinuousLinearMap.sub_apply]
  exact ((continuous_boundedStrongReadout_uncurry (R i) (hR i) (hB i)).comp
    ((continuous_apply i).prodMk hW)).sub
    ((averagedWeightedReadout _ _ _ _ _).continuous.comp hW)

set_option maxHeartbeats 800000 in
/-- The norm growth coming directly from a bounded response readout. -/
theorem norm_weightedCenteredResponseError_le
    (L : ℕ+) (I : Finset (Fin L))
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (R : Fin L → Θ → E →L[ℝ] H) {M : ℝ} (hM : 0 ≤ M)
    (hR : ∀ i v, Continuous (fun a => R i a v))
    (hB : ∀ i a, ‖R i a‖ ≤ M)
    (W : (Fin L → Θ) → E) (a : Fin L → Θ) :
    ‖weightedCenteredResponseError L I μ₀ R M hR hB W a‖ ≤ 2*M*‖W a‖ := by
  let J (i : Fin L) := averagedWeightedReadout (depthMarginal μ₀ (layerDepth L i)) (R i) M
    (fun v => (hR i v).aestronglyMeasurable) (hB i)
  let F (i : Fin L) := R i (a i) (W a)-J i (W a)
  have hMean (i : Fin L) : ‖J i (W a)‖ ≤ M*‖W a‖ := by
    dsimp only [J]
    rw [averagedWeightedReadout_apply]
    simpa only [probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ:=depthMarginal μ₀ (layerDepth L i)) (Filter.Eventually.of_forall
      fun b => ((R i b).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hB i b) (norm_nonneg _)))
  have hF (i : Fin L) : ‖F i‖ ≤ 2*M*‖W a‖ := by
    exact (norm_sub_le _ _).trans ((add_le_add
      (((R i (a i)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hB i _) (norm_nonneg _)))
      (hMean i)).trans_eq (by ring))
  have h := norm_finWeightedRow_time_sub_le L.property I F (fun _ => 0)
    (by positivity : 0 ≤ 2*M*‖W a‖) (fun i _ => by simpa only [sub_zero] using hF i)
  simpa only [Finset.sum_const_zero,smul_zero,sub_zero] using h

omit [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] in
/-- Literal nodal Markov inequality, independent of any time supremum. -/
theorem weightedCenteredNode_probability_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V : Ω → H) {C ε : ℝ} (hε : 0 < ε)
    (hI : Integrable (fun a => ‖V a‖^4) P)
    (h : (∫ a, ‖V a‖^4 ∂P) ≤ C) :
    P {a | ε ≤ ‖V a‖} ≤ ENNReal.ofReal (C/ε^4) := by
  let A : Set Ω := {a | ε ≤ ‖V a‖}
  have he : {a | ε^4 ≤ ‖V a‖^4} = A := by
    ext a
    exact (pow_le_pow_iff_left₀ hε.le (norm_nonneg _) (by decide : 4 ≠ 0))
  have hm := (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall
    fun a => pow_nonneg (norm_nonneg (V a)) 4) hI (ε^4)).trans h
  rw [he] at hm
  have hb : (P A).toReal ≤ C/ε^4 := by
    apply (le_div_iff₀ (pow_pos hε 4)).2
    simpa only [mul_comm,measureReal_def] using hm
  calc
    P A = ENNReal.ofReal (P A).toReal := (ENNReal.ofReal_toReal (measure_ne_top P A)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hb

end CompositionalNetwork
