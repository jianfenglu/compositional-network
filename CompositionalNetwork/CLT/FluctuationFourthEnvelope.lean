import CompositionalNetwork.CLT.PopulationEnvelopeRMS

/-! Fourth-power transfer for a realized population forcing envelope. -/
namespace CompositionalNetwork
open MeasureTheory Filter
open scoped ENNReal

/-- Scalar convex splitting with the exact fourth power. -/
theorem add_pow_four_le (a b : ℝ) :
    (a+b)^4 ≤ 8*(a^4+b^4) := by
  have h₁ : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]
  have h₂ : (a^2+b^2)^2 ≤ 2*(a^4+b^4) := by nlinarith [sq_nonneg (a^2-b^2)]
  have h₃ := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
  rw [mul_pow,← pow_mul] at h₃
  nlinarith only [h₂,h₃]

/-- Pointwise profile bounds affine in the envelope and its RMS imply
the required data fourth moment with a single finite random majorant. -/
theorem lintegral_fluctuation_fourth_le
    {α : Type*} [MeasurableSpace α] (ρ : Measure α) [IsProbabilityMeasure ρ]
    (W : α → ℝ≥0∞) (hW : Measurable W) (f : α → ℝ)
    {D S : ℝ} (hD : 0 ≤ D) (hS : 0 ≤ S)
    (hf : ∀ᵐ x ∂ρ, 0 ≤ f x ∧ f x ≤ D*(1+S+(W x).toReal))
    (hE : ENNReal.ofReal ((1+S)^4) ≤ 8*(2+∫⁻ x, (W x)^8 ∂ρ)) :
    (∫⁻ x, ENNReal.ofReal (f x^4) ∂ρ) ≤
      (72:ℝ≥0∞)*ENNReal.ofReal (D^4)*(2+∫⁻ x, (W x)^8 ∂ρ) := by
  have hb (x : α) : ENNReal.ofReal ((W x).toReal^4) ≤ 1+(W x)^8 := by
    have h : (W x).toReal^4 ≤ 1+(W x).toReal^8 := by
      nlinarith [sq_nonneg ((W x).toReal^4-1/2)]
    apply (ENNReal.ofReal_le_ofReal h).trans
    rw [ENNReal.ofReal_add (by norm_num) (by positivity),ENNReal.ofReal_one,
      ENNReal.ofReal_pow (ENNReal.toReal_nonneg)]
    exact add_le_add le_rfl (pow_le_pow_left' ENNReal.ofReal_toReal_le 8)
  have hL : (∫⁻ x, ENNReal.ofReal (f x^4) ∂ρ) ≤
      ∫⁻ x, 8*ENNReal.ofReal (D^4)*(ENNReal.ofReal ((1+S)^4)+(1+(W x)^8)) ∂ρ := by
    apply lintegral_mono_ae
    filter_upwards [hf] with x hx
    have hPow := pow_le_pow_left₀ hx.1 hx.2 4
    rw [mul_pow] at hPow
    have hr := mul_le_mul_of_nonneg_left (add_pow_four_le (1+S) (W x).toReal)
      (pow_nonneg hD 4)
    have h := ENNReal.ofReal_le_ofReal (hPow.trans hr)
    rw [ENNReal.ofReal_mul (pow_nonneg hD _), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_add (by positivity) (by positivity)] at h
    simp only [ENNReal.ofReal_ofNat] at h
    change ENNReal.ofReal (f x^4) ≤ 8*ENNReal.ofReal (D^4)*
      (ENNReal.ofReal ((1+S)^4)+(1+(W x)^8))
    apply h.trans
    calc
      _ ≤ ENNReal.ofReal (D^4)*(8*(ENNReal.ofReal ((1+S)^4)+(1+(W x)^8))) :=
        mul_le_mul_right (mul_le_mul_right (add_le_add le_rfl (hb x)) 8) _
      _ = _ := by ring

  have hw8 := hW.pow_const 8
  have hint : (∫⁻ x, 8*ENNReal.ofReal (D^4)*(ENNReal.ofReal ((1+S)^4)+(1+(W x)^8)) ∂ρ) =
      8*ENNReal.ofReal (D^4)*(ENNReal.ofReal ((1+S)^4)+(1+∫⁻ x, (W x)^8 ∂ρ)) := by
    rw [lintegral_const_mul _ (measurable_const.add (measurable_const.add hw8)),
      lintegral_add_left measurable_const,lintegral_add_left measurable_const]
    simp
  rw [hint] at hL
  apply hL.trans
  have hh : ENNReal.ofReal ((1+S)^4)+(1+∫⁻ x, (W x)^8 ∂ρ) ≤
      9*(2+∫⁻ x, (W x)^8 ∂ρ) := by
    have hs : 1+∫⁻ x, (W x)^8 ∂ρ ≤ 2+∫⁻ x, (W x)^8 ∂ρ :=
      add_le_add (by norm_num) le_rfl
    calc
      _ ≤ 8*(2+∫⁻ x, (W x)^8 ∂ρ)+(2+∫⁻ x, (W x)^8 ∂ρ) := add_le_add hE hs
      _ = _ := by rw [show (9:ℝ≥0∞) = 8+1 by norm_num, add_mul,one_mul]
  calc
    _ ≤ 8*ENNReal.ofReal (D^4)*(9*(2+∫⁻ x, (W x)^8 ∂ρ)) := mul_le_mul_right hh _
    _ = _ := by rw [← mul_assoc, mul_right_comm (8:ℝ≥0∞) (ENNReal.ofReal (D^4)) 9]; norm_num

end CompositionalNetwork
