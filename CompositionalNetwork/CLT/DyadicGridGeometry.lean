import Mathlib.Topology.UnitInterval
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic

/-! Exact floor rounding on nested dyadic square grids. -/
namespace CompositionalNetwork
open Set Filter

private theorem dyadicNat_pos (n : ℕ) : 0 < (2:ℕ)^n := by positivity
private theorem dyadicReal_pos (n : ℕ) : 0 < (2:ℝ)^n := by positivity

/-- The integer grid index, with the right endpoint included. -/
noncomputable def dyadicRoundIndex (n : ℕ) (x : unitInterval) : Fin ((2:ℕ)^n+1) :=
  ⟨⌊(2:ℝ)^n*(x:ℝ)⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (by
    push_cast
    exact mul_le_of_le_one_right (dyadicReal_pos n).le x.property.2))⟩

/-- A point of the closed dyadic grid. -/
noncomputable def dyadicGridPoint (n : ℕ) (i : Fin ((2:ℕ)^n+1)) : unitInterval :=
  ⟨(i.val:ℝ)/(2:ℝ)^n, by positivity, (div_le_one (dyadicReal_pos n)).2 (by
    exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩

/-- The canonical lower rounding, exactly retaining the right endpoint. -/
noncomputable def dyadicRound (n : ℕ) (x : unitInterval) : unitInterval :=
  dyadicGridPoint n (dyadicRoundIndex n x)

theorem dyadicRound_le (n : ℕ) (x : unitInterval) : (dyadicRound n x:ℝ) ≤ x := by
  apply (div_le_iff₀ (dyadicReal_pos n)).2
  rw [mul_comm]
  exact Nat.floor_le (mul_nonneg (dyadicReal_pos n).le x.property.1)

theorem sub_dyadicRound_lt_mesh (n : ℕ) (x : unitInterval) :
    (x:ℝ)-(dyadicRound n x:ℝ) < ((2:ℝ)^n)⁻¹ := by
  have H := Nat.lt_floor_add_one ((2:ℝ)^n*(x:ℝ))
  rw [← one_div]
  apply (lt_div_iff₀ (dyadicReal_pos n)).2
  change ((x:ℝ)-((⌊(2:ℝ)^n*(x:ℝ)⌋₊:ℕ):ℝ)/(2:ℝ)^n)*(2:ℝ)^n < 1
  rw [sub_mul, div_mul_cancel₀ _ (dyadicReal_pos n).ne']
  linarith

/-- Every coarse point is an exact point of the next finer grid. -/
def dyadicGridDouble (n : ℕ) (i : Fin ((2:ℕ)^n+1)) : Fin ((2:ℕ)^(n+1)+1) :=
  ⟨2*i.val, by
    rw [pow_succ' (2:ℕ)]
    omega⟩

theorem dyadicGridPoint_double (n : ℕ) (i : Fin ((2:ℕ)^n+1)) :
    dyadicGridPoint (n+1) (dyadicGridDouble n i) = dyadicGridPoint n i := by
  apply Subtype.ext
  change ((2*i.val:ℕ):ℝ)/(2:ℝ)^(n+1) = (i.val:ℝ)/(2:ℝ)^n
  rw [pow_succ',Nat.cast_mul]
  push_cast
  field_simp

private theorem dyadicRoundIndex_double_le (n : ℕ) (x : unitInterval) :
    (dyadicGridDouble n (dyadicRoundIndex n x)).val ≤ (dyadicRoundIndex (n+1) x).val := by
  change 2*⌊(2:ℝ)^n*(x:ℝ)⌋₊ ≤ ⌊(2:ℝ)^(n+1)*(x:ℝ)⌋₊
  have hnon : 0 ≤ (2:ℝ)^(n+1)*(x:ℝ) := mul_nonneg (dyadicReal_pos _).le x.property.1
  refine (Nat.le_floor_iff hnon).2 ?_
  rw [pow_succ',Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg (dyadicReal_pos _).le x.property.1)) (by norm_num)

private theorem dyadicRoundIndex_le_double_add_one (n : ℕ) (x : unitInterval) :
    (dyadicRoundIndex (n+1) x).val ≤ (dyadicGridDouble n (dyadicRoundIndex n x)).val + 1 := by
  apply Nat.le_of_lt_succ
  change ⌊(2:ℝ)^(n+1)*(x:ℝ)⌋₊ < (2*⌊(2:ℝ)^n*(x:ℝ)⌋₊+1)+1
  have hnon : 0 ≤ (2:ℝ)^(n+1)*(x:ℝ) := mul_nonneg (dyadicReal_pos _).le x.property.1
  refine (Nat.floor_lt hnon).2 ?_
  push_cast
  rw [pow_succ',mul_assoc]
  linarith only [Nat.lt_floor_add_one ((2:ℝ)^n*(x:ℝ))]

/-- Consecutive lower rounds lie in one neighboring fine cell. -/
theorem dist_dyadicRound_succ_le_mesh (n : ℕ) (x : unitInterval) :
    dist (dyadicRound (n+1) x) (dyadicRound n x) ≤ ((2:ℝ)^(n+1))⁻¹ := by
  rw [show dyadicRound n x = dyadicGridPoint (n+1) (dyadicGridDouble n (dyadicRoundIndex n x)) from
    (dyadicGridPoint_double n _).symm]
  let u := (dyadicRoundIndex (n+1) x).val
  let v := (dyadicGridDouble n (dyadicRoundIndex n x)).val
  have huv : (v:ℝ) ≤ (u:ℝ) := by exact_mod_cast dyadicRoundIndex_double_le n x
  have huv' : (u:ℝ) ≤ (v:ℝ)+1 := by exact_mod_cast dyadicRoundIndex_le_double_add_one n x
  change |(u:ℝ)/(2:ℝ)^(n+1)-(v:ℝ)/(2:ℝ)^(n+1)| ≤ _
  rw [← sub_div, abs_div, abs_of_nonneg (sub_nonneg.mpr huv),
    abs_of_pos (dyadicReal_pos _), ← one_div]
  exact div_le_div_of_nonneg_right (by linarith only [huv']) (dyadicReal_pos _).le

/-- Nearby coordinates have neighboring lower rounds on the same grid. -/
theorem dist_dyadicRound_pair_le_mesh (n : ℕ) (x y : unitInterval)
    (h : dist x y ≤ ((2:ℝ)^n)⁻¹) :
    dist (dyadicRound n x) (dyadicRound n y) ≤ ((2:ℝ)^n)⁻¹ := by
  have h0 (a b : unitInterval) (hab : a ≤ b) (h : dist a b ≤ ((2:ℝ)^n)⁻¹) :
      dist (dyadicRound n a) (dyadicRound n b) ≤ ((2:ℝ)^n)⁻¹ := by
    let N := (2:ℝ)^n
    have hN : 0 < N := dyadicReal_pos n
    let A := (dyadicRoundIndex n a).val
    let B := (dyadicRoundIndex n b).val
    have hAB : A ≤ B := Nat.floor_mono (mul_le_mul_of_nonneg_left hab hN.le)
    have hΔ : (b:ℝ)-(a:ℝ) ≤ N⁻¹ := by
      change |(a:ℝ)-(b:ℝ)| ≤ _ at h
      rw [abs_of_nonpos (sub_nonpos.mpr (show (a:ℝ) ≤ (b:ℝ) from hab)), neg_sub] at h
      exact h
    have hBlt : N*(b:ℝ) < (A:ℝ)+2 := by
      have hM := mul_le_mul_of_nonneg_right hΔ hN.le
      rw [inv_mul_cancel₀ hN.ne'] at hM
      have hA := Nat.lt_floor_add_one (N*(a:ℝ))
      change N*(a:ℝ) < (A:ℝ)+1 at hA
      linarith only [hM,hA]
    have hA' : B ≤ A+1 := by
      apply Nat.le_of_lt_succ
      apply (Nat.floor_lt (mul_nonneg hN.le b.property.1)).2
      push_cast
      linarith only [hBlt]
    have hAℝ : (A:ℝ) ≤ (B:ℝ) := by exact_mod_cast hAB
    have hBℝ : (B:ℝ) ≤ (A:ℝ)+1 := by exact_mod_cast hA'
    change |(A:ℝ)/N-(B:ℝ)/N| ≤ N⁻¹
    rw [← sub_div,abs_div,abs_of_nonpos (sub_nonpos.mpr hAℝ),neg_sub,abs_of_pos hN,← one_div]
    exact div_le_div_of_nonneg_right (by linarith only [hBℝ]) hN.le
  rcases le_total x y with hxy|hyx
  · exact h0 x y hxy h
  · rw [dist_comm] at h ⊢
    exact h0 y x hyx h

end CompositionalNetwork
