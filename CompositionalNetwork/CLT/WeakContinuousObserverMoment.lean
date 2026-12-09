import CompositionalNetwork.CLT.NonnegativeMomentClosure
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Uniform square control gives ordinary expectations of signed continuous
observations under weak convergence. -/
namespace CompositionalNetwork.CLT
open MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]

private theorem continuous_nonnegative_integral_limit
    (P : ℕ → ProbabilityMeasure E) (Q : ProbabilityMeasure E)
    (hPQ : Tendsto P atTop (𝓝 Q))
    (g : E → ℝ≥0) (hg : Continuous g) (C : ℝ≥0)
    (hC : ∀ n, (∫⁻ x, (g x : ℝ≥0∞)^2 ∂(P n : Measure E)) ≤ ↑C) :
    Integrable (fun x => (g x : ℝ)) (Q : Measure E) ∧
      (∀ n, Integrable (fun x => (g x : ℝ)) (P n : Measure E)) ∧
      Tendsto (fun n => ∫ x, (g x : ℝ) ∂(P n : Measure E))
        atTop (𝓝 (∫ x, (g x : ℝ) ∂(Q : Measure E))) := by
  let A (P₀ : ProbabilityMeasure E) : ProbabilityMeasure ℝ≥0 := P₀.map hg.measurable.aemeasurable
  have hA : Tendsto (fun n => A (P n)) atTop (𝓝 (A Q)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P Q hPQ hg
  have hSqM : Measurable (fun x : ℝ≥0 => (x : ℝ≥0∞)^2) :=
    ENNReal.continuous_coe.measurable.pow_const 2
  have hASq (n : ℕ) :
      (∫⁻ x : ℝ≥0, (x : ℝ≥0∞)^2 ∂(A (P n) : Measure ℝ≥0)) ≤ ↑C := by
    simpa only [A,ProbabilityMeasure.toMeasure_map,lintegral_map hSqM hg.measurable,
      Function.comp_apply] using hC n
  have hInt := tendsto_nonnegative_mean_of_uniform_square _ _ hA C hASq
  let M (P₀ : ProbabilityMeasure E) := ∫⁻ x, (g x : ℝ≥0∞) ∂(P₀ : Measure E)
  have hM : Tendsto (fun n => M (P n)) atTop (𝓝 (M Q)) := by
    simpa only [M,A,ProbabilityMeasure.toMeasure_map,
      lintegral_map ENNReal.continuous_coe.measurable hg.measurable,Function.comp_apply] using hInt
  have hMn (n : ℕ) : M (P n) ≤ 1 + ↑C := by
    calc
      _ ≤ ∫⁻ x, (1 + (g x : ℝ≥0∞)^2) ∂(P n : Measure E) := by
        apply lintegral_mono
        intro x
        by_cases h : (g x : ℝ≥0∞) ≤ 1
        · exact h.trans le_self_add
        · exact (by exact le_self_pow₀ (le_of_not_ge h) (by decide) :
            (g x : ℝ≥0∞) ≤ (g x : ℝ≥0∞)^2).trans le_add_self
      _ = _ + (∫⁻ x, (g x : ℝ≥0∞)^2 ∂(P n : Measure E)) := by
        rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
      _ ≤ _ := add_le_add_right (hC n) 1
  have hMQ : M Q ≤ 1 + ↑C := isClosed_Iic.mem_of_tendsto hM (Eventually.of_forall hMn)
  have hfin : (1 + ↑C : ℝ≥0∞) < ⊤ := ENNReal.add_lt_top.2
    ⟨ENNReal.one_lt_top,ENNReal.coe_lt_top⟩
  have hgR : Continuous (fun x => (g x : ℝ)) := NNReal.continuous_coe.comp hg
  have hRI (P₀ : ProbabilityMeasure E) (hf : M P₀ < ⊤) :
      Integrable (fun x => (g x : ℝ)) (P₀ : Measure E) := by
    refine ⟨hgR.aestronglyMeasurable,hasFiniteIntegral_iff_enorm.2 ?_⟩
    simpa only [M,Real.enorm_eq_ofReal (NNReal.coe_nonneg _),ENNReal.ofReal_coe_nnreal] using hf
  have hRe (P₀ : ProbabilityMeasure E) :
      (M P₀).toReal = ∫ x, (g x : ℝ) ∂(P₀ : Measure E) := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x => (g x).coe_nonneg) hgR.aestronglyMeasurable]
    simp only [M,ENNReal.ofReal_coe_nnreal]
  refine ⟨hRI Q (hMQ.trans_lt hfin),fun n => hRI _ ((hMn n).trans_lt hfin),?_⟩
  have h := (ENNReal.tendsto_toReal (hMQ.trans_lt hfin).ne).comp hM
  change Tendsto (fun n => (M (P n)).toReal) atTop (𝓝 (M Q).toReal) at h
  simpa only [hRe] using h

/-- Pass the *ordinary* expectation of a signed continuous observer across
weak convergence, given only a uniform squared-moment invoice before the limit. -/
theorem continuous_integral_tendsto_of_uniform_observer_square
    (P : ℕ → ProbabilityMeasure E) (Q : ProbabilityMeasure E)
    (hPQ : Tendsto P atTop (𝓝 Q)) (f : E → ℝ) (hf : Continuous f) (C : ℝ≥0)
    (hC : ∀ n, (∫⁻ x, ENNReal.ofReal (f x)^2 ∂(P n : Measure E)) ≤ ↑C)
    (hCneg : ∀ n, (∫⁻ x, ENNReal.ofReal (-f x)^2 ∂(P n : Measure E)) ≤ ↑C) :
    Integrable f (Q : Measure E) ∧
      Tendsto (fun n => ∫ x, f x ∂(P n : Measure E)) atTop
        (𝓝 (∫ x, f x ∂(Q : Measure E))) := by
  let p (x : E) := Real.toNNReal (f x)
  let m (x : E) := Real.toNNReal (-f x)
  have hp : Continuous p := continuous_real_toNNReal.comp hf
  have hm : Continuous m := continuous_real_toNNReal.comp hf.neg
  obtain ⟨hP,hPn,hPl⟩ := continuous_nonnegative_integral_limit P Q hPQ p hp C (by
    simpa only [p,ENNReal.ofReal_eq_coe_nnreal] using hC)
  obtain ⟨hM,hMn,hMl⟩ := continuous_nonnegative_integral_limit P Q hPQ m hm C (by
    simpa only [m,ENNReal.ofReal_eq_coe_nnreal] using hCneg)
  have hId (x : E) : f x = (p x : ℝ)-(m x : ℝ) := by
    change f x = max (f x) 0 - max (-f x) 0
    by_cases hx : 0 ≤ f x
    · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),sub_zero]
    · rw [max_eq_right (le_of_not_ge hx),max_eq_left (neg_nonneg.mpr (le_of_not_ge hx)),
        zero_sub,neg_neg]
  refine ⟨?_,?_⟩
  · have hh := hP.sub hM
    change Integrable (fun x => (p x : ℝ)-(m x : ℝ)) (Q : Measure E) at hh
    simpa only [← hId] using hh
  · have hEq (n : ℕ) :
        (∫ x, f x ∂(P n : Measure E)) =
          (∫ x, (p x : ℝ) ∂(P n : Measure E)) - ∫ x, (m x : ℝ) ∂(P n : Measure E) := by
      simp_rw [← integral_sub (hPn n) (hMn n),← hId]
    have hEqQ : (∫ x, f x ∂(Q : Measure E)) =
        (∫ x, (p x : ℝ) ∂(Q : Measure E)) - ∫ x, (m x : ℝ) ∂(Q : Measure E) := by
      simp_rw [← integral_sub hP hM,← hId]
    simpa only [← hEq,← hEqQ] using hPl.sub hMl

end CompositionalNetwork.CLT
