import CompositionalNetwork.CLT.PointwiseCompactness
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! Turn uniform second moments under common projections into compact containment. -/
namespace CompositionalNetwork
open MeasureTheory Set Filter
open scoped ENNReal

private theorem measure_tail_of_sq_mean
    {E : Type*} [MeasurableSpace E] {μ : Measure E} {g : E → ℝ}
    (hg : Integrable (fun x => g x ^ 2) μ) {d b : ℝ}
    (hd : 0 < d) (hb : 0 ≤ b)
    (hI : (∫ x, g x ^ 2 ∂μ) ≤ d^2*b) :
    μ {x | d < g x} ≤ ENNReal.ofReal b := by
  have hdd : 0 < d^2 := sq_pos_of_pos hd
  let f (x : E) := ENNReal.ofReal (g x ^ 2)
  have hMap (x : E) (hx : x ∈ {x | d < g x}) : x ∈ {x | ENNReal.ofReal (d^2) ≤ f x} := by
    change d < g x at hx
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hd.le hx.le 2)
  refine (measure_mono hMap).trans ?_
  apply (meas_ge_le_lintegral_div hg.aemeasurable.ennreal_ofReal
    (ENNReal.ofReal_ne_zero_iff.mpr hdd) ENNReal.ofReal_ne_top).trans
  rw [show (∫⁻ x, f x ∂μ) = ENNReal.ofReal (∫ x, g x ^ 2 ∂μ) from
    (ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall fun _ => sq_nonneg _)).symm]
  apply (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hdd))
    (Or.inl ENNReal.ofReal_ne_top)).2
  rw [← ENNReal.ofReal_mul hb, mul_comm b]
  exact ENNReal.ofReal_le_ofReal hI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E]

/-- Whole-family compact containment from uniformly small exact
finite-rank residual second moments. Bound the union of bad residual
events by a geometric series. This does not assume a weak limit. -/
theorem exists_compact_of_uniform_projection_secondMoments
    {A : Type*} (μ : A → Measure E) {B : ℝ} (hB : 0 ≤ B)
    (hInt : ∀ i (D : E →L[ℝ] E), Integrable (fun x => ‖D x‖ ^ 2) (μ i))
    (hN : ∀ i, (∫ x, ‖x‖ ^ 2 ∂μ i) ≤ B)
    (hT : ∀ ε > (0 : ℝ), ∃ (S : Submodule ℝ E) (P : E →L[ℝ] E),
      FiniteDimensional ℝ S ∧ (∀ x, P x ∈ S) ∧ (∀ x, ‖P x‖ ≤ ‖x‖) ∧
      ∀ i, (∫ x, ‖x - P x‖ ^ 2 ∂μ i) ≤ ε^2)
    {η : ℝ} (hη : 0 < η) :
    ∃ K : Set E, IsCompact K ∧ ∀ i, μ i Kᶜ ≤ ENNReal.ofReal η := by
  let β : ℝ := η / 2
  have hβ : 0 < β := by dsimp [β]; positivity
  let R : ℝ := Real.sqrt ((B+1)/β)
  have hR : 0 < R := Real.sqrt_pos.2 (div_pos (by linarith only [hB]) hβ)
  have hRs : R^2 * β = B+1 := by
    rw [show R^2 = (B+1)/β from Real.sq_sqrt (by positivity)]
    exact div_mul_cancel₀ _ hβ.ne'
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  let b (n : ℕ) : ENNReal := ENNReal.ofReal β * ((2 : ENNReal)⁻¹)^(n+1)
  have hb0 (n : ℕ) : b n ≠ 0 := by
    dsimp [b]
    exact mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hβ)
      (pow_ne_zero _ (ENNReal.inv_ne_zero.2 (by norm_num)))
  have hbt (n : ℕ) : b n ≠ ⊤ := by dsimp [b]; finiteness
  have hb (n : ℕ) : 0 < (b n).toReal := ENNReal.toReal_pos (hb0 n) (hbt n)
  have hbSum : (∑' n, b n) = ENNReal.ofReal β := by
    simp only [b, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two,
      inv_inv]
    rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  let ε (n : ℕ) := d n * Real.sqrt (b n).toReal
  have hε (n : ℕ) : 0 < ε n := mul_pos (hd n) (Real.sqrt_pos.2 (hb n))
  have hεs (n : ℕ) : ε n ^ 2 = d n ^ 2 * (b n).toReal := by
    dsimp [ε]
    rw [mul_pow, Real.sq_sqrt (hb n).le]
  choose S P hS hPS hPN hProj using fun n => hT (ε n) (hε n)
  have hApprox (n : ℕ) : TotallyBounded (P n '' {x : E | ‖x‖ ≤ R}) := by
    letI : FiniteDimensional ℝ (S n) := hS n
    letI : ProperSpace (S n) := FiniteDimensional.proper ℝ _
    apply ((isCompact_closedBall (0 : S n) R).image (continuous_subtype_val : Continuous (fun x : S n => (x : E)))).totallyBounded.subset
    rintro z ⟨x, hx, rfl⟩
    refine ⟨⟨P n x, hPS n x⟩, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hPN n x).trans hx
  have hRtail (i : A) : μ i {x | R < ‖x‖} ≤ ENNReal.ofReal β := by
    apply measure_tail_of_sq_mean
    · exact hInt i (ContinuousLinearMap.id ℝ E)
    · exact hR
    · exact hβ.le
    · rw [hRs]; exact (hN i).trans (by linarith)
  have hQ (i : A) (n : ℕ) : μ i {x | d n < ‖x - P n x‖} ≤ b n := by
    rw [← ENNReal.ofReal_toReal (hbt n)]
    apply measure_tail_of_sq_mean
    · exact hInt i (ContinuousLinearMap.id ℝ E - P n)
    · exact hd n
    · exact (hb n).le
    · rw [← hεs]; exact hProj n i
  obtain ⟨K, hK, hm⟩ := exists_compact_of_uniform_projection_tails μ R (fun n x => P n x) d
    (fun n => (P n).continuous) hApprox
    (fun _ he => by simpa only [d, Nat.cast_add, Nat.cast_one] using exists_nat_one_div_lt he)
    (ENNReal.ofReal β) b hRtail hQ
  refine ⟨K, hK, fun i => (hm i).trans_eq ?_⟩
  rw [hbSum, ← ENNReal.ofReal_add hβ.le hβ.le, show β + β = η by dsimp [β]; ring]

end CompositionalNetwork
