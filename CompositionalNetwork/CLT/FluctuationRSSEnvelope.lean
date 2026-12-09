import CompositionalNetwork.LLN.ParameterCouplingVelocity

/-! Elementary RMS bookkeeping for the square-integrable population envelope. -/
namespace CompositionalNetwork
open MeasureTheory Filter

/-- RMS estimate from a pathwise affine envelope, allowing a coefficient
that already includes the exact inverse CLT normalization. -/
theorem sampling_rms_le_of_ae_le_add
    {α : Type*} [MeasurableSpace α] (ρ : Measure α) [IsProbabilityMeasure ρ]
    (f w : α → ℝ) {c b : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hw2 : Integrable (fun x => w x ^ 2) ρ)
    (hf : ∀ᵐ x ∂ρ, 0 ≤ f x ∧ f x ≤ c*(b+w x)) :
    Real.sqrt (∫ x, f x^2 ∂ρ) ≤ c*(2*(b+Real.sqrt (∫ x, w x^2 ∂ρ))) := by
  let S := Real.sqrt (∫ x, w x^2 ∂ρ)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hS2 : S^2 = ∫ x, w x^2 ∂ρ := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hDom : Integrable (fun x => c^2*(2*(b^2+w x^2))) ρ :=
    ((integrable_const _).add hw2).const_mul _ |>.const_mul _
  have hMono := integral_mono_of_nonneg (f:=fun x => f x^2) (ae_of_all _ fun _ => sq_nonneg _) hDom
    (hf.mono fun x hx => by
      have hPos := hx.1.trans hx.2
      have h₁ := pow_le_pow_left₀ hx.1 hx.2 2
      have h₂ : (b+w x)^2 ≤ 2*(b^2+w x^2) := by nlinarith [sq_nonneg (b-w x)]
      rw [mul_pow] at h₁
      exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)))
  rw [integral_const_mul,integral_const_mul,integral_add (integrable_const _) hw2,
    integral_const,probReal_univ,one_smul,← hS2] at hMono
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  apply hMono.trans
  calc
    _ ≤ c^2*(4*(b+S)^2) := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hb hS]) (sq_nonneg _)
    _ = _ := by ring

end CompositionalNetwork
