import CompositionalNetwork.CLT.NativeParameterRMSDepot
import CompositionalNetwork.CLT.UniformGridComparison

/-! Take the norm of the actual finite-depth error ledger. This isolates the
C.12 algebra from the already separate probabilistic weighted-row bounds. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory
open scoped BigOperators Interval

variable {E F P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem native_operator_sum_bound (L : ℕ+) (I : Finset (Fin L))
    (A : Fin L → E →L[ℝ] F) (u : Fin L → E) {B : ℝ}
    (_hB : 0 ≤ B) (hA : ∀ j, ‖A j‖ ≤ B) :
    ‖∑ j ∈ I, (L.val : ℝ)⁻¹ • A j (u j)‖ ≤
      (B/(L.val : ℝ))*∑ j ∈ I, ‖u j‖ := by
  have h := inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) L.val)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ I, (B/(L.val : ℝ))*‖u j‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h, div_eq_mul_inv, mul_comm B, mul_assoc]
      exact mul_le_mul_of_nonneg_left (((A j).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hA j) (norm_nonneg _))) h
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Literal forward error identity, with a single combined local/weighted/
Riemann error vector already accounted for. -/
theorem nativeForwardError_prefixBound (L : ℕ+) (k : Fin (L.val+1))
    (J : Fin L → E →L[ℝ] E) (K : Fin L → P →L[ℝ] E)
    (g : Fin (L.val+1) → E) (q : PiLp 2 (fun _ : Fin L => P))
    (R : E) (B ε : ℝ) (hB : 0 ≤ B)
    (hJ : ∀ j, ‖J j‖ ≤ B) (hK : ∀ j, ‖K j‖ ≤ B) (hR : ‖R‖ ≤ ε)
    (hEq : g k =
      (∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => j.val < k.val),
        (L.val : ℝ)⁻¹ • J j (g j.castSucc)) +
      (∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => j.val < k.val),
        (L.val : ℝ)⁻¹ • K j (q j)) + R) :
    ‖g k‖ ≤ B*layerRMS L q+ε+
      (B/(L.val : ℝ))*∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => j.val < k.val),
        ‖g j.castSucc‖ := by
  let I := (Finset.univ : Finset (Fin L)).filter (fun j => j.val < k.val)
  let S := ∑ j ∈ I, (L.val : ℝ)⁻¹ • J j (g j.castSucc)
  let Pq := ∑ j ∈ I, (L.val : ℝ)⁻¹ • K j (q j)
  change g k = S+Pq+R at hEq
  rw [hEq]
  calc
    _ ≤ (‖S‖+‖Pq‖)+‖R‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ((B/(L.val : ℝ))*∑ j ∈ I, ‖g j.castSucc‖)+B*layerRMS L q+ε :=
      add_le_add (add_le_add (native_operator_sum_bound L I J _ hB hJ)
        (norm_weightedLayerParameterError_le_layerRMS L K q I hB hK)) hR
    _ = _ := by dsimp only [I]; ring

/-- Literal adjoint error identity, preserving H_{j+1} on the strict suffix. -/
theorem nativeAdjointError_suffixBound (L : ℕ+) (k : Fin (L.val+1))
    (J : Fin L → F →L[ℝ] F) (B : Fin L → E →L[ℝ] F) (D : Fin L → P →L[ℝ] F)
    (term : E →L[ℝ] F) (g : Fin (L.val+1) → E) (h : Fin (L.val+1) → F)
    (q : PiLp 2 (fun _ : Fin L => P)) (R : F) (C ε : ℝ) (hC : 0 ≤ C)
    (hJ : ∀ j, ‖J j‖ ≤ C) (hB : ∀ j, ‖B j‖ ≤ C) (hD : ∀ j, ‖D j‖ ≤ C)
    (hTerm : ∀ z, ‖term z‖ ≤ ‖z‖) (hR : ‖R‖ ≤ ε)
    (hEq : h k = term (g (Fin.last L.val)) +
      (∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => k.val ≤ j.val),
        (L.val : ℝ)⁻¹ • J j (h j.succ)) +
      (∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => k.val ≤ j.val),
        (L.val : ℝ)⁻¹ • B j (g j.castSucc)) +
      (∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => k.val ≤ j.val),
        (L.val : ℝ)⁻¹ • D j (q j)) + R) :
    ‖h k‖ ≤ ‖g (Fin.last L.val)‖ +
      (C/(L.val : ℝ))*(∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => k.val ≤ j.val),
        ‖h j.succ‖) +
      (C/(L.val : ℝ))*(∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => k.val ≤ j.val),
        ‖g j.castSucc‖) + C*layerRMS L q + ε := by
  rw [hEq]
  refine (norm_add_le _ _).trans (add_le_add ?_ hR)
  refine (norm_add_le _ _).trans (add_le_add ?_
    (norm_weightedLayerParameterError_le_layerRMS L D q _ hC hD))
  refine (norm_add_le _ _).trans (add_le_add ?_ (native_operator_sum_bound L _ B _ hC hB))
  exact (norm_add_le _ _).trans (add_le_add (hTerm _) (native_operator_sum_bound L _ J _ hC hJ))

end CompositionalNetwork.CLT
