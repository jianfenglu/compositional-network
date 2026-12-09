import CompositionalNetwork.CLT.FluctuationRSSEnvelope
import CompositionalNetwork.CLT.SamplingPathDataEnvelope

/-! Quantitative passage from the exact positive population envelope to RMS. -/
namespace CompositionalNetwork
open MeasureTheory Filter
open scoped ENNReal

/-- A finite eighth moment of a positive population envelope pays the
fourth moment of its RMS, without any boundedness of initialization labels. -/
theorem populationEnvelopeRMS_receipt
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Measure α) [IsProbabilityMeasure ρ]
    (W : Ω → α → ℝ≥0∞) (hW : Measurable (Function.uncurry W))
    (hInt : (∫⁻ a, ∫⁻ x, (W a x)^8 ∂ρ ∂P) ≠ ∞) :
    ∀ᵐ a ∂P, (∀ᵐ x ∂ρ, W a x ≠ ∞) ∧
      Integrable (fun x => (W a x).toReal^2) ρ ∧
      ENNReal.ofReal ((1+Real.sqrt (∫ x, (W a x).toReal^2 ∂ρ))^4) ≤
        8*(2+∫⁻ x, (W a x)^8 ∂ρ) := by
  have hProd : Measurable (Function.uncurry (fun a x => (W a x)^8)) := hW.pow_const 8
  filter_upwards [ae_lt_top (Measurable.lintegral_prod_right' hProd) hInt] with a ha
  have hWa : Measurable (W a) := hW.comp (measurable_const.prodMk measurable_id)
  have hnot : ∀ᵐ x ∂ρ, W a x ≠ ∞ := by
    filter_upwards [ae_lt_top (hWa.pow_const 8) ha.ne] with x hx
    intro h
    simp [h] at hx
  let w (x : α) := (W a x).toReal
  have hw : Measurable w := hWa.ennreal_toReal
  have h8 : Integrable (fun x => w x^8) ρ := by
    refine ⟨(hw.pow_const 8).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun x => by positivity : 0 ≤ᵐ[ρ] fun x => w x^8)).mpr ?_⟩
    apply lt_of_le_of_lt (lintegral_mono fun x => ?_) ha
    rw [ENNReal.ofReal_pow (by positivity)]
    exact pow_le_pow_left' ENNReal.ofReal_toReal_le 8
  have h4 : Integrable (fun x => w x^4) ρ := by
    apply Integrable.mono' ((integrable_const (1:ℝ)).add h8) (hw.pow_const 4).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      change w x^4 ≤ 1+w x^8
      nlinarith [sq_nonneg (w x^4-1/2)]
  have h2 : Integrable (fun x => w x^2) ρ := by
    apply Integrable.mono' ((integrable_const (1:ℝ)).add h4) (hw.pow_const 2).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      change w x^2 ≤ 1+w x^4
      nlinarith [sq_nonneg (w x^2-1/2)]
  let S := Real.sqrt (∫ x, w x^2 ∂ρ)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hSS : S^2 = ∫ x, w x^2 ∂ρ := Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))
  have hS4 : S^4 ≤ ∫ x, w x^4 ∂ρ := by
    have hh := parameterCoupling_integral_le_rms ρ h2
      (show Integrable (fun x => (w x^2)^2) ρ by simpa only [← pow_mul] using h4)
      (ae_of_all _ fun x => sq_nonneg _)
    rw [← hSS] at hh
    have hnon : 0 ≤ ∫ x, w x^4 ∂ρ := integral_nonneg fun x => by positivity
    have hhsq := (Real.le_sqrt (sq_nonneg S) hnon).mp (by simpa only [← pow_mul] using hh)
    simpa only [← pow_mul] using hhsq
  have hh₀ : (1+S)^2 ≤ 2*(1+S^2) := by nlinarith [sq_nonneg (S-1)]
  have hh₁ : (1+S^2)^2 ≤ 2*(1+S^4) := by nlinarith [sq_nonneg (S^2-1)]
  have hh₄ : (1+S)^4 ≤ 8*(1+S^4) := by
    have hh := pow_le_pow_left₀ (sq_nonneg _) hh₀ 2
    rw [mul_pow,← pow_mul] at hh
    nlinarith only [hh,hh₁]
  have hFourth : (∫ x, w x^4 ∂ρ) ≤ 1+∫ x, w x^8 ∂ρ := by
    have hb := integral_mono h4 ((integrable_const (1:ℝ)).add h8)
      (fun x => by
        change w x^4 ≤ 1+w x^8
        nlinarith [sq_nonneg (w x^4-1/2)])
    simpa [integral_add (integrable_const (μ:=ρ) (1:ℝ)) h8] using hb
  have hBoch : ENNReal.ofReal (∫ x, w x^8 ∂ρ) ≤ ∫⁻ x, (W a x)^8 ∂ρ := by
    rw [ofReal_integral_eq_lintegral_ofReal h8 (ae_of_all _ fun x => by positivity)]
    apply lintegral_mono
    intro x
    change ENNReal.ofReal (w x^8) ≤ (W a x)^8
    rw [ENNReal.ofReal_pow (by positivity)]
    exact pow_le_pow_left' ENNReal.ofReal_toReal_le 8
  refine ⟨hnot,h2,?_⟩
  change ENNReal.ofReal ((1+S)^4) ≤ _
  apply (ENNReal.ofReal_le_ofReal (hh₄.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (hS4.trans hFourth)) (by norm_num)))).trans
  rw [show 8*(1+(1+∫ x, w x^8 ∂ρ)) = 8*(2+∫ x, w x^8 ∂ρ) by ring]
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_add (by norm_num)
    (integral_nonneg fun x => by positivity)]
  simp only [ENNReal.ofReal_ofNat]
  exact mul_le_mul_right (add_le_add le_rfl hBoch) _

end CompositionalNetwork
