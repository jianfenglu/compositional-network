import CompositionalNetwork.CLT.IndependentPredictionMoment
import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.MeasureTheory.Integral.Prod

/-! Ordinary Hilbert prediction variance from weak convergence and fourth moments.
The weak limit's square integrability is derived, not assumed. -/
namespace CompositionalNetwork.CLT
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

private theorem normSquare_le_one_add_fourth (r : ℝ≥0) :
    (r : ℝ≥0∞)^2 ≤ 1 + (r : ℝ≥0∞)^4 := by
  by_cases h : (r : ℝ≥0∞) ≤ 1
  · exact (pow_le_one₀ (by positivity) h).trans (le_add_of_nonneg_right (by positivity))
  · have h₁ : 1 ≤ (r : ℝ≥0∞) := le_of_not_ge h
    exact (pow_le_pow_right₀ h₁ (by norm_num)).trans (le_add_of_nonneg_left (by positivity))

omit [InnerProductSpace ℝ E] [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem lintegral_normSquare_le
    (P : ProbabilityMeasure E) (C : ℝ≥0)
    (hC : (∫⁻ x : E, (‖x‖₊ : ℝ≥0∞)^4 ∂(P : Measure E)) ≤ ↑C) :
    (∫⁻ x : E, (‖x‖₊ : ℝ≥0∞)^2 ∂(P : Measure E)) ≤ 1 + ↑C := by
  calc
    _ ≤ ∫⁻ x : E, 1 + (‖x‖₊ : ℝ≥0∞)^4 ∂(P : Measure E) :=
      lintegral_mono fun x => normSquare_le_one_add_fourth ‖x‖₊
    _ = 1 + ∫⁻ x : E, (‖x‖₊ : ℝ≥0∞)^4 ∂(P : Measure E) := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ _ := add_le_add_right hC _

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- The actual weak output limit has a finite second Hilbert moment.
This does not require an a priori Gaussian moment theorem. -/
theorem predictionWeakLimit_memLp_two
    (Q : ℕ → ProbabilityMeasure E) (ν : ProbabilityMeasure E)
    (hQ : Tendsto Q atTop (𝓝 ν)) (C : ℝ≥0)
    (hC : ∀ n, (∫⁻ x : E, (‖x‖₊ : ℝ≥0∞)^4 ∂(Q n : Measure E)) ≤ ↑C) :
    MemLp (id : E → E) 2 (ν : Measure E) := by
  let f (x : E) : ℝ≥0 := ‖x‖₊^2
  have hf : Continuous f := continuous_nnnorm.pow 2
  have hs : Measurable (fun x : ℝ≥0 => (x : ℝ≥0∞)^2) :=
    ENNReal.continuous_coe.measurable.pow_const 2
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous Q ν hQ hf
  have hFour : ∀ n, (∫⁻ x : ℝ≥0, (x : ℝ≥0∞)^2
      ∂((Q n).map hf.measurable.aemeasurable : Measure ℝ≥0)) ≤ ↑C := by
    intro n
    rw [ProbabilityMeasure.toMeasure_map,lintegral_map hs hf.measurable]
    simpa only [f,Function.comp_apply,ENNReal.coe_pow,← pow_mul] using hC n
  have hMoment := tendsto_nonnegative_mean_of_uniform_square _ _ h C hFour
  have hRealMoment :
      Tendsto (fun n => ∫⁻ x : E, (‖x‖₊ : ℝ≥0∞)^2 ∂(Q n : Measure E))
        atTop (𝓝 (∫⁻ x : E, (‖x‖₊ : ℝ≥0∞)^2 ∂(ν : Measure E))) := by
    simpa only [ProbabilityMeasure.toMeasure_map,
      lintegral_map ENNReal.continuous_coe.measurable hf.measurable, Function.comp_apply,
      f, ENNReal.coe_pow] using hMoment
  have hLim : (∫⁻ x : E, (‖x‖₊ : ℝ≥0∞)^2 ∂(ν : Measure E)) ≤ 1 + ↑C :=
    isClosed_Iic.mem_of_tendsto hRealMoment
      (Eventually.of_forall fun n => lintegral_normSquare_le (Q n) C (hC n))
  apply (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).2
  refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, hasFiniteIntegral_iff_enorm.2 ?_⟩
  have hEq (x : E) : ‖‖x‖^2‖ₑ = (‖x‖₊ : ℝ≥0∞)^2 := by
    rw [← ofReal_norm_eq_enorm, Real.norm_of_nonneg (sq_nonneg ‖x‖),
      ENNReal.ofReal_pow (norm_nonneg x), ofReal_norm_eq_enorm, enorm_eq_nnnorm]
  simp_rw [id_eq,hEq]
  exact hLim.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top,ENNReal.coe_lt_top⟩)

omit [InnerProductSpace ℝ E] [CompleteSpace E] [BorelSpace E] in
private theorem integrable_predictionSquareProd
    (ν : Measure E) [IsProbabilityMeasure ν]
    (h₂ : MemLp (id : E → E) 2 ν) :
    Integrable (fun xy : E × E => ‖xy.1-xy.2‖^2) (ν.prod ν) :=
  ((h₂.comp_fst ν).sub (h₂.comp_snd ν)).integrable_norm_pow (by decide : 2 ≠ 0)

/-- Exactly twice the second moment for two independent centered copies.
The cross term is zero by product Fubini and the Bochner mean. -/
theorem predictionSquareProd_eq_two_secondMoment
    (ν : Measure E) [IsProbabilityMeasure ν]
    (h₂ : MemLp (id : E → E) 2 ν) (hMean : ∫ x, x ∂ν = 0) :
    (∫ xy : E × E, ‖xy.1-xy.2‖^2 ∂(ν.prod ν)) = 2 * ∫ x, ‖x‖^2 ∂ν := by
  have hSq : Integrable (fun x : E => ‖x‖^2) ν :=
    h₂.integrable_norm_pow (by decide : 2 ≠ 0)
  have h₁ : Integrable (id : E → E) ν := h₂.integrable (by norm_num)
  have hI : Integrable (fun xy : E × E => ⟪xy.1,xy.2⟫_ℝ) (ν.prod ν) :=
    h₁.op_fst_snd (continuous_fst.inner continuous_snd)
      ⟨1, fun x y => by simpa only [one_mul] using norm_inner_le_norm (𝕜:=ℝ) x y⟩ h₁
  have hCross : (∫ xy : E × E, ⟪xy.1,xy.2⟫_ℝ ∂(ν.prod ν)) = 0 := by
    rw [integral_prod _ hI]
    have hh (x : E) : (∫ y, ⟪x,y⟫_ℝ ∂ν) = 0 := by
      rw [integral_inner (by simpa only [id_eq] using h₁) x,hMean,inner_zero_right]
    simp only [hh,integral_zero]
  have hF : (∫ xy : E × E, ‖xy.1‖^2 ∂(ν.prod ν)) = ∫ x, ‖x‖^2 ∂ν := by
    rw [← integral_map measurable_fst.aemeasurable (continuous_norm.pow 2).aestronglyMeasurable,
      Measure.map_fst_prod,measure_univ,one_smul]
  have hS : (∫ xy : E × E, ‖xy.2‖^2 ∂(ν.prod ν)) = ∫ x, ‖x‖^2 ∂ν := by
    rw [← integral_map measurable_snd.aemeasurable (continuous_norm.pow 2).aestronglyMeasurable,
      Measure.map_snd_prod,measure_univ,one_smul]
  simp_rw [norm_sub_sq_real]
  have hA : Integrable (fun xy : E × E => ‖xy.1‖^2 - 2 * ⟪xy.1,xy.2⟫_ℝ) (ν.prod ν) :=
    (hSq.comp_fst ν).sub (hI.const_mul 2)
  have hB : Integrable (fun xy : E × E => 2 * ⟪xy.1,xy.2⟫_ℝ) (ν.prod ν) := hI.const_mul 2
  rw [integral_add hA (hSq.comp_snd ν), integral_sub (hSq.comp_fst ν) hB,
    integral_const_mul,hCross,hF,hS]
  ring

/-- Weak convergence plus the native bounded fourth moment yields ordinary
second-moment convergence of the literal difference of independent copies. -/
theorem independent_prediction_secondMoment_real
    (Q : ℕ → ProbabilityMeasure E) (ν : ProbabilityMeasure E)
    (hQ : Tendsto Q atTop (𝓝 ν)) (C : ℝ≥0)
    (hC : ∀ n, (∫⁻ x : E, (‖x‖₊ : ℝ≥0∞)^4 ∂(Q n : Measure E)) ≤ ↑C)
    (hMean : ∫ x, x ∂(ν : Measure E) = 0) :
    Tendsto (fun n => ∫ xy : E × E, ‖xy.1-xy.2‖^2
      ∂((Q n).prod (Q n) : Measure (E × E))) atTop
      (𝓝 (2 * ∫ x, ‖x‖^2 ∂(ν : Measure E))) := by
  have h₂ := predictionWeakLimit_memLp_two Q ν hQ C hC
  have hLimInt := integrable_predictionSquareProd (ν : Measure E) h₂
  have hpt (xy : E × E) : (squaredPredictionDifference xy : ℝ≥0∞) =
      ENNReal.ofReal (‖xy.1-xy.2‖^2) := by
    rw [squaredPredictionDifference, ENNReal.coe_pow, ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm_eq_enorm,enorm_eq_nnnorm]
  have hLimFinite :
      (∫⁻ xy : E × E, (squaredPredictionDifference xy : ℝ≥0∞)
        ∂(ν.prod ν : Measure (E × E))) ≠ ⊤ := by
    simp_rw [hpt,ProbabilityMeasure.toMeasure_prod]
    rw [← ofReal_integral_eq_lintegral_ofReal hLimInt
      (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  have hToReal (P : ProbabilityMeasure E) :
      (∫⁻ xy : E × E, (squaredPredictionDifference xy : ℝ≥0∞)
        ∂(P.prod P : Measure (E × E))).toReal =
      ∫ xy : E × E, ‖xy.1-xy.2‖^2 ∂(P.prod P : Measure (E × E)) := by
    simp_rw [hpt]
    symm
    exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      (((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable)
  have h := (ENNReal.tendsto_toReal hLimFinite).comp
    (independent_prediction_second_moments Q ν hQ C hC)
  change Tendsto (fun n => (∫⁻ x : E × E, (squaredPredictionDifference x : ℝ≥0∞)
    ∂((Q n).prod (Q n) : Measure (E × E))).toReal) atTop _ at h
  simp_rw [hToReal] at h
  rw [ProbabilityMeasure.toMeasure_prod,
    predictionSquareProd_eq_two_secondMoment (ν : Measure E) h₂ hMean] at h
  exact h

end CompositionalNetwork.CLT
