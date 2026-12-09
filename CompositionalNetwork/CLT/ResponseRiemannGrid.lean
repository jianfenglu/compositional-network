import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A tagged Banach-valued Riemann estimate on the actual common uniform grid.
The tag can be a true left tag or a mixed suffix tag whose defect has been
bounded separately, rather than being postulated equal to a sample of f. -/
namespace CompositionalNetwork
open MeasureTheory Set
open scoped BigOperators Interval

noncomputable def nativeDepthTagNode (L : ℕ) (j : ℕ) : ℝ :=
  (j : ℝ) / (L : ℝ)

theorem nativeDepthTagNode_mono (L : ℕ) : Monotone (nativeDepthTagNode L) := by
  intro i j h
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg L)

theorem nativeDepthTagNode_step (L : ℕ) (hL : L ≠ 0) (j : ℕ) :
    nativeDepthTagNode L (j+1) - nativeDepthTagNode L j = (L : ℝ)⁻¹ := by
  have hd : (L : ℝ) ≠ 0 := by exact_mod_cast hL
  unfold nativeDepthTagNode
  push_cast
  field_simp
  ring

/-- A local mismatch bound pays only once, not once per mesh cell. Both endpoints
may be arbitrary native grid points. -/
theorem norm_nativeGrid_taggedRiemann_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : ℕ) (hL : L ≠ 0) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ L)
    (f : ℝ → E) (g : ℕ → E) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ j ∈ Finset.Ico a b,
      IntervalIntegrable f volume (nativeDepthTagNode L j) (nativeDepthTagNode L (j+1)))
    (hdef : ∀ j ∈ Finset.Ico a b, ∀ s ∈
      Icc (nativeDepthTagNode L j) (nativeDepthTagNode L (j+1)), ‖g j - f s‖ ≤ B) :
    ‖(∑ j ∈ Finset.Ico a b, (L : ℝ)⁻¹ • g j) -
        ∫ s in nativeDepthTagNode L a..nativeDepthTagNode L b, f s‖ ≤ B := by
  have hwhole :
      (∑ j ∈ Finset.Ico a b,
        ∫ s in nativeDepthTagNode L j..nativeDepthTagNode L (j+1), f s) =
      ∫ s in nativeDepthTagNode L a..nativeDepthTagNode L b, f s :=
    intervalIntegral.sum_integral_adjacent_intervals_Ico hab
      (fun j hj => hf j (Finset.mem_Ico.mpr hj))
  have hconst :
      (∑ j ∈ Finset.Ico a b,
        ∫ _s in nativeDepthTagNode L j..nativeDepthTagNode L (j+1), B) =
      ∫ _s in nativeDepthTagNode L a..nativeDepthTagNode L b, B :=
    intervalIntegral.sum_integral_adjacent_intervals_Ico (μ := volume) hab
      (fun _ _ => intervalIntegrable_const)
  rw [← hwhole, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.Ico a b,
        ∫ _s in nativeDepthTagNode L j..nativeDepthTagNode L (j+1), B := by
      apply Finset.sum_le_sum
      intro j hj
      have ht := nativeDepthTagNode_mono L (Nat.le_succ j)
      have hc : IntervalIntegrable (fun _ : ℝ => g j) volume
          (nativeDepthTagNode L j) (nativeDepthTagNode L (j+1)) :=
        intervalIntegrable_const
      have heq : (L : ℝ)⁻¹ • g j -
          (∫ s in nativeDepthTagNode L j..nativeDepthTagNode L (j+1), f s) =
          ∫ s in nativeDepthTagNode L j..nativeDepthTagNode L (j+1), (g j - f s) := by
        rw [intervalIntegral.integral_sub hc (hf j hj), intervalIntegral.integral_const,
          nativeDepthTagNode_step L hL j]
      rw [heq, intervalIntegral.integral_const, smul_eq_mul]
      rw [mul_comm]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun s => g j - f s) (a := nativeDepthTagNode L j)
        (b := nativeDepthTagNode L (j+1)) (C := B) (fun s hs => by
          rw [Set.uIoc_of_le ht] at hs
          exact hdef j hj s ⟨hs.1.le, hs.2⟩)
      exact (abs_of_nonneg (sub_nonneg.mpr ht)) ▸ h
    _ ≤ B := by
      rw [hconst, intervalIntegral.integral_const, smul_eq_mul]
      have hzero : 0 ≤ nativeDepthTagNode L a :=
        div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg L)
      have hone : nativeDepthTagNode L b ≤ 1 := by
        have hd : 0 < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hL
        apply (div_le_iff₀ hd).2
        simpa using (Nat.cast_le.mpr hb : (b : ℝ) ≤ (L : ℝ))
      calc
        _ ≤ 1 * B := mul_le_mul_of_nonneg_right (by linarith) hB
        _ = B := one_mul B

end CompositionalNetwork
