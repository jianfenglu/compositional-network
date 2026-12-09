import CompositionalNetwork.CLT.TraceRankOne
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-! Same-label trace-norm estimates independent of the test rank. -/
namespace CompositionalNetwork
open MeasureTheory Filter Finset
open scoped InnerProductSpace

variable {Ω H ι : Type*} [MeasurableSpace Ω]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Evaluate the cross second moment on two Hilbert directions. The
product is on the underlying shared probability space. -/
noncomputable def crossSecondMoment (μ : Measure Ω)
    (X Y : Ω → H) (e f : H) : ℝ :=
  ∫ ω, ⟪X ω, e⟫_ℝ * ⟪Y ω, f⟫_ℝ ∂μ

/-- The covariance increment in every finite orthonormal trace test is
bounded by the same-path first-moment distances. Applied to the two
depth labels of a single initial path, this is the analytic estimate
needed in (172), before the deterministic Riemann comparison. -/
theorem sum_abs_crossSecondMoment_sub_le
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y X' Y' : Ω → H)
    (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ)
    (hX' : AEStronglyMeasurable X' μ) (hY' : AEStronglyMeasurable Y' μ)
    {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ M ∧ ‖Y ω‖ ≤ M ∧ ‖X' ω‖ ≤ M ∧ ‖Y' ω‖ ≤ M)
    (s : Finset ι) {e f : ι → H} (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f) :
    (∑ i ∈ s, |crossSecondMoment μ X Y (e i) (f i) -
      crossSecondMoment μ X' Y' (e i) (f i)|) ≤
      M * (∫ ω, ‖X ω - X' ω‖ + ‖Y ω - Y' ω‖ ∂μ) := by
  let a (i : ι) (ω : Ω) := ⟪X ω, e i⟫_ℝ * ⟪Y ω, f i⟫_ℝ
  let b (i : ι) (ω : Ω) := ⟪X' ω, e i⟫_ℝ * ⟪Y' ω, f i⟫_ℝ
  have hI {U V : Ω → H} (hU : AEStronglyMeasurable U μ) (hV : AEStronglyMeasurable V μ)
      (hB : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ M ∧ ‖V ω‖ ≤ M) (i : ι) :
      Integrable (fun ω => ⟪U ω, e i⟫_ℝ * ⟪V ω, f i⟫_ℝ) μ := by
    apply Integrable.of_bound ((hU.inner aestronglyMeasurable_const).mul
      (hV.inner aestronglyMeasurable_const)) ((M * ‖e i‖) * (M * ‖f i‖))
    filter_upwards [hB] with ω hw
    rw [norm_mul]
    exact mul_le_mul
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hw.1 (norm_nonneg _)))
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hw.2 (norm_nonneg _)))
      (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))
  have ha (i : ι) : Integrable (a i) μ :=
    hI hX hY (hBound.mono fun _ h => ⟨h.1, h.2.1⟩) i
  have hb (i : ι) : Integrable (b i) μ :=
    hI hX' hY' (hBound.mono fun _ h => ⟨h.2.2.1, h.2.2.2⟩) i
  let d (i : ι) (ω : Ω) := |a i ω - b i ω|
  have hd (i : ι) : Integrable (d i) μ := (ha i).sub (hb i) |>.abs
  have hDist : Integrable (fun ω => ‖X ω - X' ω‖ + ‖Y ω - Y' ω‖) μ := by
    apply Integrable.of_bound (((hX.sub hX').norm).add ((hY.sub hY').norm)) (4 * M)
    filter_upwards [hBound] with ω hw
    have hx := (norm_sub_le (X ω) (X' ω)).trans (add_le_add hw.1 hw.2.2.1)
    have hy := (norm_sub_le (Y ω) (Y' ω)).trans (add_le_add hw.2.1 hw.2.2.2)
    simp only [Pi.add_apply, Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    linarith
  calc
    _ ≤ ∑ i ∈ s, ∫ ω, d i ω ∂μ := by
      apply Finset.sum_le_sum
      intro i _
      change |(∫ ω, a i ω ∂μ) - (∫ ω, b i ω ∂μ)| ≤ _
      rw [← integral_sub (ha i) (hb i), ← Real.norm_eq_abs]
      simpa only [Real.norm_eq_abs, d] using
        norm_integral_le_integral_norm (f := fun ω => a i ω - b i ω) (μ := μ)
    _ = ∫ ω, ∑ i ∈ s, d i ω ∂μ := (integral_finset_sum s fun i _ => hd i).symm
    _ ≤ ∫ ω, M * (‖X ω - X' ω‖ + ‖Y ω - Y' ω‖) ∂μ := by
      apply integral_mono_ae (integrable_finset_sum s fun i _ => hd i) (hDist.const_mul _)
      filter_upwards [hBound] with ω hω
      apply (sum_abs_rankOne_secant_le s he hf (X ω) (Y ω) (X' ω) (Y' ω)).trans
      rw [mul_add]
      exact add_le_add
        ((mul_le_mul_of_nonneg_left hω.2.1 (norm_nonneg _)).trans_eq (mul_comm _ _))
        (mul_le_mul_of_nonneg_right hω.2.2.1 (norm_nonneg _))
    _ = _ := integral_const_mul _ _

end CompositionalNetwork
