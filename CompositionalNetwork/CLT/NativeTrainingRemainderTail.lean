import CompositionalNetwork.CLT.NativeWidthProbability
import CompositionalNetwork.CLT.NativeFluctuationMeasurableEnvelope

/-! Markov from the measurable C.9 majorant. No continuity or
measurability of an uncountable supremum of raw remainders is assumed. -/
namespace CompositionalNetwork.CLT
open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem nativeRemainder_tail_of_measurable_fourthEnvelope
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (E : Ω → ℝ≥0∞) (hE : Measurable E)
    (R : Ω → ℝ) {C δ B ε : ℝ}
    (hε : 0 < ε)
    (hB : (∫⁻ a, E a ∂μ) ≤ ENNReal.ofReal B)
    (hR : ∀ᵐ a ∂μ, R a ≤ C*δ*(1+Real.sqrt (E a).toReal)) :
    μ {a | ε ≤ R a} ≤
      (ENNReal.ofReal (2*C^2*δ^2)*(1+ENNReal.ofReal B))/ENNReal.ofReal (ε^2) := by
  let k := ENNReal.ofReal (2*C^2*δ^2)
  let r := ENNReal.ofReal (ε^2)
  let f (a : Ω) := k*(1+E a)
  have hf : Measurable f := measurable_const.mul (measurable_const.add hE)
  have hr : r ≠ 0 := by dsimp [r]; simp [hε.ne']
  have hr' : r ≠ ∞ := ENNReal.ofReal_ne_top
  have hfinite : ∀ᵐ a ∂μ, E a < ∞ := ae_lt_top hE (ne_of_lt (hB.trans_lt ENNReal.ofReal_lt_top))
  have he : {a | ε ≤ R a} ≤ᵐ[μ] {a | r ≤ f a} := by
    filter_upwards [hfinite,hR] with a ha hRa ha'
    change ε ≤ R a at ha'
    change ENNReal.ofReal (ε^2) ≤ ENNReal.ofReal (2*C^2*δ^2)*(1+E a)
    have hEE : ENNReal.ofReal (E a).toReal = E a := ENNReal.ofReal_toReal ha.ne
    have hh₁ : ε^2 ≤ (C*δ*(1+Real.sqrt (E a).toReal))^2 :=
      pow_le_pow_left₀ hε.le (ha'.trans hRa) 2
    have hh₂ : (1+Real.sqrt (E a).toReal)^2 ≤ 2*(1+(E a).toReal) := by
      nlinarith only [sq_nonneg (1-Real.sqrt (E a).toReal),
        Real.sq_sqrt (ENNReal.toReal_nonneg : 0 ≤ (E a).toReal)]
    have hh : ε^2 ≤ (2*C^2*δ^2)*(1+(E a).toReal) := by
      refine hh₁.trans ?_
      calc
        _ = (C*δ)^2*(1+Real.sqrt (E a).toReal)^2 := by ring
        _ ≤ (C*δ)^2*(2*(1+(E a).toReal)) := mul_le_mul_of_nonneg_left hh₂ (by positivity)
        _ = _ := by ring
    have hh' := ENNReal.ofReal_le_ofReal hh
    rwa [ENNReal.ofReal_mul (by positivity : 0 ≤ 2*C^2*δ^2),
      ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,ENNReal.ofReal_one,hEE] at hh'
  have hF : (∫⁻ a, f a ∂μ) ≤ k*(1+ENNReal.ofReal B) := by
    unfold f
    rw [lintegral_const_mul _ (measurable_const.add hE),lintegral_add_left measurable_const,
      lintegral_const, measure_univ,mul_one]
    exact mul_le_mul_right (add_le_add_right hB 1) _
  apply (ENNReal.le_div_iff_mul_le (Or.inl hr) (Or.inl hr')).2
  rw [mul_comm]
  exact ((mul_le_mul_right (measure_mono_ae he) r).trans
    (mul_meas_ge_le_lintegral hf r)).trans hF

end CompositionalNetwork.CLT

