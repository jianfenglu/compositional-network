module

public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The forward Taylor remainder in C.12, and the differentiable-input
interface used for both adjoint and parameter coefficients. -/

public section
namespace CompositionalNetwork.CLT

open Set
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A first-order Taylor remainder with a globally Lipschitz derivative.
The constant is not sharp, and does not depend on a finite grid. -/
theorem norm_firstOrderTaylor_le
    {f : E → F} {D : E → E →L[ℝ] F} (hD : ∀ x, HasFDerivAt f (D x) x)
    {K : ℝ≥0} (hLip : LipschitzWith K D) (x v : E) :
    ‖f (x + v) - f x - D x v‖ ≤ (K : ℝ) * ‖v‖ ^ 2 := by
  let g : ℝ → F := fun t => f (x + t • v) - f x - t • D x v
  let dg : ℝ → F := fun t => (D (x + t • v) - D x) v
  have hg (t : ℝ) : HasDerivAt g (dg t) t := by
    have hv : HasDerivAt (fun u : ℝ => x + u • v) v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
    have hf := (hD (x + t • v)).comp_hasDerivAt t hv
    have hq := (hf.sub (hasDerivAt_const t (f x))).sub ((hasDerivAt_id' t).smul_const (D x v))
    simpa only [g,dg, Function.comp_def, sub_zero, one_smul, ContinuousLinearMap.sub_apply] using hq
  have hb (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : ‖dg t‖ ≤ (K : ℝ) * ‖v‖ ^ 2 := by
    change ‖(D (x + t • v) - D x) v‖ ≤ _
    have hx : ‖D (x + t • v) - D x‖ ≤ (K : ℝ) * ‖x + t • v - x‖ :=
      hLip.norm_sub_le _ _
    have hd : ‖x + t • v - x‖ ≤ ‖v‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
    calc
      _ ≤ ‖D (x + t • v) - D x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((K : ℝ) * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (hx.trans (mul_le_mul_of_nonneg_left hd K.coe_nonneg)) (norm_nonneg _)
      _ = _ := by ring
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := g)
    (fun t _ => (hg t).hasDerivWithinAt) hb
  simpa only [g, zero_smul, one_smul, add_zero, sub_self, sub_zero] using he

theorem norm_prod_sq_le_add_sq
    {Z Θ : Type*} [NormedAddCommGroup Z] [NormedAddCommGroup Θ] (g : Z) (q : Θ) :
    ‖(g, q)‖ ^ 2 ≤ ‖g‖ ^ 2 + ‖q‖ ^ 2 := by
  change max ‖g‖ ‖q‖ ^ 2 ≤ _
  rcases le_total ‖g‖ ‖q‖ with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (sq_nonneg _)

variable {Z Θ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- On the physical pair of perturbations, the forward term of (263)
is cubic in the fluctuation scale δ = L^{-1/2}. -/
theorem norm_scaled_forwardTaylor_le
    {f : (Z × Θ) → F} {D : (Z × Θ) → (Z × Θ) →L[ℝ] F}
    (hD : ∀ x, HasFDerivAt f (D x) x) {K : ℝ≥0} (hLip : LipschitzWith K D)
    (x : Z × Θ) (g : Z) (q : Θ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖δ • (f (x + δ • (g, q)) - f x - δ • D x (g, q))‖
      ≤ (K : ℝ) * δ ^ 3 * (‖g‖ ^ 2 + ‖q‖ ^ 2) := by
  have h := norm_firstOrderTaylor_le hD hLip x (δ • (g, q))
  rw [map_smul] at h
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ]
  calc
    _ ≤ δ * ((K : ℝ) * ‖δ • (g, q)‖ ^ 2) := mul_le_mul_of_nonneg_left h hδ
    _ = (K : ℝ) * δ ^ 3 * ‖(g, q)‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_prod_sq_le_add_sq g q) (by positivity)

end CompositionalNetwork.CLT
