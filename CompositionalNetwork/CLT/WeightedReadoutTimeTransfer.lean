import CompositionalNetwork.CLT.WeightedCompactTimeMesh
import CompositionalNetwork.CLT.WeightedInitializedMoment

/-! Uniform compact-time transfer of a weighted row: coefficient variation
is charged on the exact response, and the population comparison uses the
same first-label law at both times. -/
namespace CompositionalNetwork
open MeasureTheory
open scoped ENNReal

variable {A τ U H : Type*} [MeasurableSpace A] [PseudoMetricSpace τ]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem norm_popCentered_readout_time_sub_le
    (ν : Measure A) [IsProbabilityMeasure ν]
    (D : τ → A → U →L[ℝ] H) (replay : τ → A → U)
    (hI : ∀ t, Integrable (fun a => D t a (replay t a)) ν)
    {B C R ε : ℝ}
    (hD : ∀ t a, ‖D t a‖ ≤ B)
    (hDL : ∀ t u a, ‖D t a-D u a‖ ≤ C*dist t u)
    (hV : ∀ t a, ‖replay t a‖ ≤ R)
    {t u : τ} (hΔ : ∀ a, ‖replay t a-replay u a‖ ≤ ε) (a : A) :
    ‖(D t a (replay t a) - ∫ b, D t b (replay t b) ∂ν) -
      (D u a (replay u a) - ∫ b, D u b (replay u b) ∂ν)‖
      ≤ 2*(B*ε+C*dist t u*R) := by
  let K := B*ε+C*dist t u*R
  have hPoint (b : A) : ‖D t b (replay t b)-D u b (replay u b)‖ ≤ K := by
    have h1 : ‖D t b (replay t b)-D t b (replay u b)‖ ≤ B*ε := by
      rw [← map_sub]
      exact ((D t b).le_opNorm _).trans
        (mul_le_mul (hD t b) (hΔ b) (norm_nonneg _) ((norm_nonneg _).trans (hD t b)))
    have h2 : ‖D t b (replay u b)-D u b (replay u b)‖ ≤ C*dist t u*R := by
      rw [← ContinuousLinearMap.sub_apply]
      exact ((D t b-D u b).le_opNorm _).trans
        (mul_le_mul (hDL t u b) (hV u b) (norm_nonneg _)
          ((norm_nonneg _).trans (hDL t u b)))
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)
  have hMean : ‖(∫ b, D t b (replay t b) ∂ν) - ∫ b, D u b (replay u b) ∂ν‖ ≤ K := by
    rw [← integral_sub (hI t) (hI u)]
    simpa only [probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ:=ν) (Filter.Eventually.of_forall hPoint)
  have heq : (D t a (replay t a) - ∫ b, D t b (replay t b) ∂ν) -
      (D u a (replay u a) - ∫ b, D u b (replay u b) ∂ν) =
      (D t a (replay t a)-D u a (replay u a)) -
      ((∫ b, D t b (replay t b) ∂ν)-∫ b, D u b (replay u b) ∂ν) := by abel
  rw [heq]
  exact (norm_sub_le _ _).trans ((add_le_add (hPoint a) hMean).trans_eq (by dsimp [K]; ring))

theorem norm_finWeightedRow_time_sub_le
    {n : ℕ} (hn : 0 < n) (I : Finset (Fin n))
    (F G : Fin n → H) {a : ℝ} (ha : 0 ≤ a) (h : ∀ i ∈ I, ‖F i-G i‖ ≤ a) :
    ‖(n:ℝ)⁻¹ • (∑ i ∈ I, F i)-(n:ℝ)⁻¹ • (∑ i ∈ I, G i)‖ ≤ a := by
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  rw [← smul_sub,← Finset.sum_sub_distrib,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hn₀.le)]
  have ho : (I.card:ℝ) ≤ n := by exact_mod_cast (I.card_le_univ.trans (by rw [Fintype.card_fin]))
  calc
    _ ≤ (n:ℝ)⁻¹*(∑ i ∈ I, ‖F i-G i‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (n:ℝ)⁻¹*(∑ _i ∈ I, a) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)
    _ ≤ (n:ℝ)⁻¹*((n:ℝ)*a) := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ho ha) (by positivity)
    _ = a := by rw [← mul_assoc,inv_mul_cancel₀ hn₀.ne',one_mul]

end CompositionalNetwork
