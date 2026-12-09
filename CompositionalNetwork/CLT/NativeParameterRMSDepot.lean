import CompositionalNetwork.CLT.LayerRMSBounds
import CompositionalNetwork.CLT.NativeLayerIndexBridge
import Mathlib.Data.Real.Sqrt

/-! C.12 empirical L²-to-L¹ bound with the exact 1/L normalization.
A prefix or suffix can use this same full RMS without overpaying in width. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory
open scoped BigOperators

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
theorem sum_subset_norm_le_sqrtWidth_mul_layerNorm
    (L : ℕ+) (x : PiLp 2 (fun _ : Fin L => E)) (I : Finset (Fin L)) :
    (∑ i ∈ I, ‖x i‖) ≤ Real.sqrt (L.val : ℝ) * ‖x‖ := by
  classical
  calc
    (∑ i ∈ I, ‖x i‖) ≤ ∑ i : Fin L, ‖x i‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun _ _ _ => norm_nonneg _)
    _ ≤ _ := by
      have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin L))
        (fun _ => (1 : ℝ)) (fun i => ‖x i‖)
      simpa [PiLp.norm_eq_of_L2] using h

omit [NormedSpace ℝ E] in
theorem inverseWidth_sum_subset_norm_le_layerRMS
    (L : ℕ+) (x : PiLp 2 (fun _ : Fin L => E)) (I : Finset (Fin L)) :
    (L.val : ℝ)⁻¹ * (∑ i ∈ I, ‖x i‖) ≤ layerRMS L x := by
  have hL : 0 < (L.val : ℝ) := Nat.cast_pos.mpr L.pos
  have hs : 0 < Real.sqrt (L.val : ℝ) := Real.sqrt_pos.mpr hL
  refine (mul_le_mul_of_nonneg_left (sum_subset_norm_le_sqrtWidth_mul_layerNorm L x I)
    (inv_nonneg.mpr hL.le)).trans_eq ?_
  unfold layerRMS
  rw [← mul_assoc]
  congr 1
  calc
    (L.val : ℝ)⁻¹ * Real.sqrt (L.val : ℝ) =
        ((Real.sqrt (L.val : ℝ))^2)⁻¹ * Real.sqrt (L.val : ℝ) := by
      rw [Real.sq_sqrt hL.le]
    _ = (Real.sqrt (L.val : ℝ))⁻¹ := by field_simp

/-- The weighted sampled C/D perturbation by actual layer errors uses a
single constant multiplying the empirical parameter RMS. -/
theorem norm_weightedLayerParameterError_le_layerRMS
    (L : ℕ+) (M : Fin L → E →L[ℝ] F) (x : PiLp 2 (fun _ : Fin L => E))
    (I : Finset (Fin L)) {B : ℝ} (hB : 0 ≤ B) (hM : ∀ i, ‖M i‖ ≤ B) :
    ‖∑ j ∈ I, (L.val : ℝ)⁻¹ • M j (x j)‖ ≤ B*layerRMS L x := by
  have hL : 0 ≤ (L.val : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ I, (L.val : ℝ)⁻¹ * (B*‖x j‖) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hL]
      exact mul_le_mul_of_nonneg_left (((M j).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hM j) (norm_nonneg _))) hL
    _ = B*((L.val : ℝ)⁻¹ * ∑ j ∈ I, ‖x j‖) := by
      simp_rw [← mul_assoc]
      rw [← Finset.mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (inverseWidth_sum_subset_norm_le_layerRMS L x I) hB

end CompositionalNetwork.CLT
