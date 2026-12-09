import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! Finite orthonormal tests of the trace norm needed in Appendix C.2. -/
namespace CompositionalNetwork
open Finset
open scoped InnerProductSpace

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Rank-one trace bound, proved directly for two arbitrary orthonormal
test families. It avoids introducing a generic Schatten library just to
bound the covariance increments of this sampling field. -/
theorem sum_abs_rankOne_pairing_le
    (s : Finset ι) {e f : ι → H} (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f)
    (x y : H) :
    (∑ i ∈ s, |⟪x, e i⟫_ℝ * ⟪y, f i⟫_ℝ|) ≤ ‖x‖ * ‖y‖ := by
  have heX : ∑ i ∈ s, |⟪x, e i⟫_ℝ|^2 ≤ ‖x‖^2 := by
    simpa only [real_inner_comm x, Real.norm_eq_abs] using he.sum_inner_products_le (s := s) x
  have hfY : ∑ i ∈ s, |⟪y, f i⟫_ℝ|^2 ≤ ‖y‖^2 := by
    simpa only [real_inner_comm y, Real.norm_eq_abs] using hf.sum_inner_products_le (s := s) y
  simp only [abs_mul]
  apply (Real.sum_mul_le_sqrt_mul_sqrt s (fun i => |⟪x, e i⟫_ℝ|) (fun i => |⟪y, f i⟫_ℝ|)).trans
  calc
    _ ≤ Real.sqrt (‖x‖^2) * Real.sqrt (‖y‖^2) :=
      mul_le_mul (Real.sqrt_le_sqrt heX) (Real.sqrt_le_sqrt hfY) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- The exact two-term rank-one secant bound used under the coupled
depth-path law in (172). The constant does not depend on the number of
orthonormal directions. -/
theorem sum_abs_rankOne_secant_le
    (s : Finset ι) {e f : ι → H} (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f)
    (x y x' y' : H) :
    (∑ i ∈ s, |⟪x, e i⟫_ℝ * ⟪y, f i⟫_ℝ -
      ⟪x', e i⟫_ℝ * ⟪y', f i⟫_ℝ|) ≤ ‖x - x'‖ * ‖y‖ + ‖x'‖ * ‖y - y'‖ := by
  calc
    _ ≤ ∑ i ∈ s, (|⟪x - x', e i⟫_ℝ * ⟪y, f i⟫_ℝ| +
        |⟪x', e i⟫_ℝ * ⟪y - y', f i⟫_ℝ|) := by
      apply Finset.sum_le_sum
      intro i _
      rw [show ⟪x, e i⟫_ℝ * ⟪y, f i⟫_ℝ - ⟪x', e i⟫_ℝ * ⟪y', f i⟫_ℝ =
        ⟪x - x', e i⟫_ℝ * ⟪y, f i⟫_ℝ + ⟪x', e i⟫_ℝ * ⟪y - y', f i⟫_ℝ by
          simp only [inner_sub_left]
          ring]
      exact abs_add_le _ _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (sum_abs_rankOne_pairing_le s he hf (x - x') y)
        (sum_abs_rankOne_pairing_le s he hf x' (y - y'))

end CompositionalNetwork
