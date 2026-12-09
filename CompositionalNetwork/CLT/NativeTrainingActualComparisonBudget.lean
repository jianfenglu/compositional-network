import CompositionalNetwork.CLT.RemainderGridBudget

/-! Scalar width arithmetic for the C.12 comparison, separate from the
physical model, so rechecking the bound does not normalize any operator. -/
namespace CompositionalNetwork.CLT

theorem nativeTraining_comparisonBudget
    {W P C₁ C₂ CP BF CR δ : ℝ}
    (hW : 0 ≤ W) (hP : 0 ≤ P) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hCP : 0 ≤ CP)
    (hBF : 0 ≤ BF) (hCR : 0 ≤ CR) (hδ : 0 ≤ δ) :
    let ε := 3*W + δ*(3*C₁+(C₂+CP)*P+BF*CR)
    let Btot := 3+3*C₁+C₂+CP+BF*CR
    0 ≤ ε ∧ (3*W+δ*(3*C₁+C₂*P) ≤ ε) ∧ (δ*(BF*CR+CP*P) ≤ ε) ∧
      ε ≤ Btot*(W+(1+P)*δ) := by
  intro ε Btot
  have hBFCR : 0 ≤ BF*CR := mul_nonneg hBF hCR
  have hCPp : 0 ≤ CP*P := mul_nonneg hCP hP
  have hC₂p : 0 ≤ C₂*P := mul_nonneg hC₂ hP
  have h3W : 0 ≤ 3*W := by positivity
  have h3C : 0 ≤ 3*C₁ := by positivity
  have hI₁ : 3*C₁+C₂*P ≤ 3*C₁+(C₂+CP)*P+BF*CR := by
    nlinarith only [hCPp,hBFCR]
  have hI₂ : BF*CR+CP*P ≤ 3*C₁+(C₂+CP)*P+BF*CR := by
    nlinarith only [h3C,hC₂p]
  have h3 : 3 ≤ Btot := by dsimp only [Btot]; linarith only [h3C,hC₂,hCP,hBFCR]
  have hA : 3*C₁+BF*CR ≤ Btot := by dsimp only [Btot]; linarith only [hC₂,hCP]
  have hB : C₂+CP ≤ Btot := by dsimp only [Btot]; linarith only [h3C,hBFCR]
  have hR : 3*C₁+(C₂+CP)*P+BF*CR ≤ Btot*(1+P) := by
    calc
      _ = (3*C₁+BF*CR)+(C₂+CP)*P := by ring
      _ ≤ Btot+Btot*P := add_le_add hA (mul_le_mul_of_nonneg_right hB hP)
      _ = _ := by ring
  refine ⟨by dsimp only [ε]; positivity,add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hI₁ hδ),?_,?_⟩
  · have hh := add_le_add h3W (mul_le_mul_of_nonneg_left hI₂ hδ)
    simpa only [zero_add] using hh
  · calc
      ε ≤ Btot*W+δ*(Btot*(1+P)) :=
        add_le_add (mul_le_mul_of_nonneg_right h3 hW) (mul_le_mul_of_nonneg_left hR hδ)
      _ = _ := by ring

end CompositionalNetwork.CLT
