import CompositionalNetwork.CLT.NativeFiniteFluctuation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Deterministic depth stability for the forced finite fluctuations.
The noise is accumulated before taking norms, avoiding an (L^{1/2})
loss from summing individual absolute increments. -/
namespace CompositionalNetwork

variable {E : Type*} [NormedAddCommGroup E]

/-- A discrete Gronwall bound for a network state minus its accumulated
noise path. It uses the full maximum of the accumulated path, not a sum
of the absolute sizes of its successive increments. -/
theorem gridFluctuation_bound_of_accumulated_forward
    (L : ℕ+) (u w : Fin (L.val+1) → E) {K B W : ℝ}
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hW : 0 ≤ W) (hw : ∀ i, ‖w i‖ ≤ W)
    (hStep : ∀ j : Fin L,
      ‖(u j.succ-w j.succ)-(u j.castSucc-w j.castSucc)‖ ≤
        (L.val:ℝ)⁻¹*(K*‖u j.castSucc‖+B)) :
    ∀ i, ‖u i‖ ≤ W+Real.exp (K+1)*(‖u 0-w 0‖+K*W+B) := by
  let δ := (L.val:ℝ)⁻¹
  let v (i : Fin (L.val+1)) := ‖u i-w i‖
  let C := K*W+B
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hS (i : Fin L) : v i.succ + C ≤ (1+δ*(K+1))*(v i.castSucc+C) := by
    have hu (j : Fin (L.val+1)) : ‖u j‖ ≤ v j+W :=
      (norm_le_norm_sub_add _ _).trans (add_le_add le_rfl (hw j))
    have htri : v i.succ ≤ v i.castSucc+δ*(K*‖u i.castSucc‖+B) :=
      ((norm_le_norm_sub_add (u i.succ-w i.succ) (u i.castSucc-w i.castSucc)).trans
        (add_le_add (hStep i) le_rfl)).trans_eq (add_comm _ _)
    have hu' : K*‖u i.castSucc‖+B ≤ K*v i.castSucc+C := by
      exact (add_le_add (mul_le_mul_of_nonneg_left (hu _) hK) (le_refl _)).trans_eq (by dsimp [C]; ring)
    have htri' := htri.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu' hδ))
    have hδv : 0 ≤ δ*v i.castSucc := by exact mul_nonneg hδ (norm_nonneg _)
    nlinarith only [htri', hδv, mul_nonneg hδ (mul_nonneg hK hC)]
  have hrec (i : Fin (L.val+1)) : v i+C ≤ (1+δ*(K+1))^i.val*(v 0+C) := by
    induction i using Fin.induction with
    | zero => simp
    | succ j hj =>
      refine (hS j).trans ((mul_le_mul_of_nonneg_left hj (by positivity)).trans_eq ?_)
      rw [Fin.val_succ,Fin.val_castSucc,pow_succ']
      ring
  have hExp (i : Fin (L.val+1)) : (1+δ*(K+1))^i.val ≤ Real.exp (K+1) := by
    calc
      _ ≤ (Real.exp (δ*(K+1)))^i.val :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (δ*(K+1)) |>.trans' (by ring_nf; rfl)) _
      _ = Real.exp ((i.val:ℝ)*(δ*(K+1))) := by rw [← Real.exp_nat_mul]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hi : (i.val:ℝ) ≤ L.val := by exact_mod_cast Nat.le_of_lt_succ i.isLt
        have hL : (L.val:ℝ) ≠ 0 := by exact_mod_cast L.property.ne'
        have hMul : (i.val:ℝ)*δ ≤ 1 := by
          dsimp [δ]
          exact (mul_le_mul_of_nonneg_right hi (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq
            (mul_inv_cancel₀ hL)
        rw [← mul_assoc]
        exact mul_le_of_le_one_left (by positivity) hMul
  intro i
  have h' := hrec i
  have h'' := hExp i
  have hfi : v i ≤ Real.exp (K+1)*(v 0+C) :=
    ((le_add_of_nonneg_right hC).trans h').trans
      (mul_le_mul_of_nonneg_right h'' (add_nonneg (norm_nonneg _) hC))
  calc
    _ ≤ v i+W := (norm_le_norm_sub_add _ _).trans (add_le_add le_rfl (hw i))
    _ ≤ Real.exp (K+1)*(v 0+C)+W := add_le_add hfi le_rfl
    _ = _ := by dsimp [v,C]; ring

end CompositionalNetwork
