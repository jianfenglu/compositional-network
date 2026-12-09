import CompositionalNetwork.CLT.RemainderGridBudget
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The actual left-cell quadrature discrepancy is of order δ³ per
cell after the original √L fluctuation rescaling. -/

namespace CompositionalNetwork.CLT

open MeasureTheory Set
open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

@[expose] noncomputable def scaledCellRemainder (f : ℝ → E) (a b c : ℝ) : E :=
  c • ∫ r in a..b, f a - f r

omit [CompleteSpace E] in
/-- A deterministic per-cell receiver for the true continuum depth drift
in (263) and (269). No consistency inequality is assumed for the finite
trajectory. -/
theorem norm_scaledCellRemainder_le
    (f : ℝ → E) {a b δ K : ℝ} (hδ : 0 < δ) (hStep : b - a = δ ^ 2)
    (hLip : ∀ r ∈ Icc a b, ‖f a - f r‖ ≤ K * |r-a|) (hK : 0 ≤ K) :
    ‖scaledCellRemainder f a b δ⁻¹‖ ≤ K * δ ^ 3 := by
  have hab : a ≤ b := sub_nonneg.mp (hStep ▸ sq_nonneg δ)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun r => f a - f r)
    (a := a) (b := b) (C := K * δ ^ 2) (by
      intro r hr
      rw [uIoc_of_le hab] at hr
      refine (hLip r (Ioc_subset_Icc_self hr)).trans ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hr.1.le), ← hStep]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 _) hK)
  rw [abs_of_nonneg (sub_nonneg.mpr hab), hStep] at h
  unfold scaledCellRemainder
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hδ.le)]
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hδ.le)).trans_eq ?_
  have hh : δ⁻¹ * δ = 1 := inv_mul_cancel₀ hδ.ne'
  calc
    δ⁻¹ * (K * δ ^ 2 * δ ^ 2) = (δ⁻¹ * δ) * (K * δ ^ 3) := by ring
    _ = _ := by rw [hh, one_mul]

/-- Exact separation of the centered left evaluation and the actual
depth integration error. -/
theorem scaledCellSplit
    (f : ℝ → E) (y : E) {a b c δ : ℝ}
    (hδ : c * (b-a) = δ) (hf : IntervalIntegrable f volume a b) :
    δ • y - c • (∫ r in a..b, f r) =
      δ • (y - f a) + scaledCellRemainder f a b c := by
  rw [scaledCellRemainder, intervalIntegral.integral_sub intervalIntegrable_const hf,
    intervalIntegral.integral_const, smul_sub, smul_sub, smul_smul, hδ]
  abel

end CompositionalNetwork.CLT
