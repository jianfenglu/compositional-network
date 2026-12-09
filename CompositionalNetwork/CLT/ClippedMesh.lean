import CompositionalNetwork.CLT.FiniteForcing

/-! Geometric accounting for the one partial covariance cell in C.2. -/
namespace CompositionalNetwork
open Finset

/-- The exact length of a cell clipped at a common lower depth cutoff. -/
theorem forcingWeight_mul_mesh_eq_clipped_length (L : ℕ+) (i : Fin L) (q : ℝ) :
    (L.val : ℝ)⁻¹ * forcingWeight L i q =
      min q (llnDepthGrid L i.succ) - min q (llnDepthGrid L i.castSucc) := by
  have hMesh := llnDepthGrid_succ_sub_castSucc L i
  have hL : 0 < (L.val : ℝ) := Nat.cast_pos.mpr L.pos
  by_cases hlo : q ≤ llnDepthGrid L i.castSucc
  · rw [forcingWeight_eq_zero_of_le L i hlo, mul_zero, min_eq_left hlo,
      min_eq_left (hlo.trans (llnDepthGrid_castSucc_le_succ L i)), sub_self]
  by_cases hhi : llnDepthGrid L i.succ ≤ q
  · rw [forcingWeight_eq_one_of_right_le L i hhi, mul_one,
      min_eq_right hhi, min_eq_right ((llnDepthGrid_castSucc_le_succ L i).trans hhi), hMesh]
  · have hlo' := (lt_of_not_ge hlo).le
    have hhi' := (lt_of_not_ge hhi).le
    rw [forcingWeight_eq_cell L i hlo' hhi', min_eq_left hhi', min_eq_right hlo',
      ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]

private theorem intersect_at_most_one_partial_cell (L : ℕ+) {i j : Fin L} {q : ℝ}
    (hi : llnDepthGrid L i.castSucc < q ∧ q < llnDepthGrid L i.succ)
    (hj : llnDepthGrid L j.castSucc < q ∧ q < llnDepthGrid L j.succ) :
    i = j := by
  by_contra hn
  have hL : 0 < (L.val : ℝ) := Nat.cast_pos.mpr L.pos
  have hOrdered {u v : Fin L} (huv : u < v) :
      llnDepthGrid L u.succ ≤ llnDepthGrid L v.castSucc := by
    apply div_le_div_of_nonneg_right _ hL.le
    exact_mod_cast Nat.succ_le_of_lt huv
  rcases lt_or_gt_of_ne hn with hij | hji
  · exact (lt_irrefl q) ((hi.2.trans_le (hOrdered hij)).trans hj.1)
  · exact (lt_irrefl q) ((hj.2.trans_le (hOrdered hji)).trans hi.1)

private theorem weight_product_eq_of_not_partial (L : ℕ+) (i : Fin L) (s r : ℝ)
    (h : ¬(llnDepthGrid L i.castSucc < min s r ∧ min s r < llnDepthGrid L i.succ)) :
    forcingWeight L i s * forcingWeight L i r = forcingWeight L i (min s r) := by
  by_cases hlow : min s r ≤ llnDepthGrid L i.castSucc
  · rcases le_total s r with hsr | hrs
    · rw [min_eq_left hsr] at hlow ⊢
      rw [forcingWeight_eq_zero_of_le L i hlow, zero_mul]
    · rw [min_eq_right hrs] at hlow ⊢
      rw [forcingWeight_eq_zero_of_le L i hlow, mul_zero]
  · have hhi : llnDepthGrid L i.succ ≤ min s r :=
      le_of_not_gt fun hq => h ⟨lt_of_not_ge hlow, hq⟩
    rw [forcingWeight_eq_one_of_right_le L i (hhi.trans (min_le_left _ _)),
      forcingWeight_eq_one_of_right_le L i (hhi.trans (min_le_right _ _)),
      forcingWeight_eq_one_of_right_le L i hhi, mul_one]

/-- At most one unit in the unnormalized row is incurred by replacing
the product of two interpolation weights by the shorter overlap. -/
theorem sum_abs_forcingWeight_product_sub_le_one (L : ℕ+) (s r : ℝ) :
    (∑ i : Fin L,
      |forcingWeight L i s * forcingWeight L i r - forcingWeight L i (min s r)|) ≤ 1 := by
  classical
  let P (i : Fin L) := llnDepthGrid L i.castSucc < min s r ∧ min s r < llnDepthGrid L i.succ
  by_cases he : ∃ i, P i
  · obtain ⟨j, hj⟩ := he
    rw [Finset.sum_eq_single j]
    · apply abs_le.mpr
      have hA : 0 ≤ forcingWeight L j s * forcingWeight L j r :=
        mul_nonneg (forcingWeight_nonneg L j s) (forcingWeight_nonneg L j r)
      have hB : forcingWeight L j s * forcingWeight L j r ≤ 1 :=
        (mul_le_of_le_one_right (forcingWeight_nonneg L j s) (forcingWeight_le_one L j r)).trans
          (forcingWeight_le_one L j s)
      exact ⟨by linarith only [hA, forcingWeight_le_one L j (min s r)],
        by linarith only [hB, forcingWeight_nonneg L j (min s r)]⟩
    · intro i _ hi
      have hn : ¬ P i := fun hp => hi (intersect_at_most_one_partial_cell L hp hj)
      rw [weight_product_eq_of_not_partial L i s r hn, sub_self, abs_zero]
    · simp
  · have hs : ∀ i : Fin L, |forcingWeight L i s * forcingWeight L i r -
        forcingWeight L i (min s r)| = 0 := by
      intro i
      rw [weight_product_eq_of_not_partial L i s r (fun hi => he ⟨i, hi⟩), sub_self, abs_zero]
    simp [hs]

end CompositionalNetwork
