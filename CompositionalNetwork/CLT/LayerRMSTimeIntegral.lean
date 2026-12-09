import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The real parameter error is the normalized finite-dimensional
Hilbert RMS. Its Bochner integration preserves the literal coordinates. -/

namespace CompositionalNetwork.CLT

open MeasureTheory
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The real finite-layer RMS appearing in C.12. -/
noncomputable def layerRMS (L : ℕ+) (x : PiLp 2 (fun _ : Fin L => E)) : ℝ :=
  (Real.sqrt (L.val : ℝ))⁻¹ * ‖x‖

omit [NormedSpace ℝ E] in
theorem layerRMS_eq_sqrt (L : ℕ+) (x : PiLp 2 (fun _ : Fin L => E)) :
    layerRMS L x = Real.sqrt ((∑ j : Fin L, ‖x j‖ ^ 2) / L.val) := by
  rw [layerRMS, PiLp.norm_eq_of_L2, Real.sqrt_div (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  rw [div_eq_mul_inv, mul_comm]

variable [CompleteSpace E]

/-- Exact same-coordinate Minkowski estimate, corresponding to revised
(280), for continuous training-time fluctuation derivatives. -/
theorem layerRMS_timeIntegral_le
    (L : ℕ+) (v : ℝ → PiLp 2 (fun _ : Fin L => E)) (hv : Continuous v)
    (x : PiLp 2 (fun _ : Fin L => E)) {t : ℝ} (ht : 0 ≤ t)
    (hx : ∀ j : Fin L, x j = ∫ s in 0..t, v s j) :
    layerRMS L x ≤ ∫ s in 0..t, layerRMS L (v s) := by
  have hV : IntervalIntegrable v volume 0 t := hv.intervalIntegrable 0 t
  have he : x = ∫ s in 0..t, v s := by
    ext j
    let A : PiLp 2 (fun _ : Fin L => E) →L[ℝ] E := PiLp.proj 2 (fun _ : Fin L => E) j
    have htA := A.intervalIntegral_comp_comm hV
    change x j = A (∫ s in 0..t, v s)
    rw [← htA]
    exact hx j
  rw [he]
  change (Real.sqrt (L.val : ℝ))⁻¹ * ‖∫ s in 0..t, v s‖ ≤
    ∫ s in 0..t, (Real.sqrt (L.val : ℝ))⁻¹ * ‖v s‖
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm ht)
    (inv_nonneg.mpr (Real.sqrt_nonneg _))

end CompositionalNetwork.CLT
