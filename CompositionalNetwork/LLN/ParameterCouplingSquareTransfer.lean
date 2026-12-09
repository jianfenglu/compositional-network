module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From deterministic two-trajectory stability to square estimates
These finite Cauchy–Schwarz steps apply to both the B.3 transfer and
the B.4 parameter-coupling proof, preserving the inverse-depth average.
-/

@[expose] public section

open scoped BigOperators

namespace CompositionalNetwork

/-- Squaring a finite mean costs no factor of the number of layers. -/
theorem sq_finMean_le_finMean_sq {L : ℕ} (hL : 0 < L) (f : Fin L → ℝ) :
    (((L : ℝ)⁻¹ * ∑ j : Fin L, f j) ^ 2) ≤ (L : ℝ)⁻¹ * ∑ j : Fin L, f j ^ 2 := by
  have hLr : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have hCS : (∑ j : Fin L, f j) ^ 2 ≤ (∑ j : Fin L, f j ^ 2) * (L : ℝ) := by
    simpa only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (fun _ => (1 : ℝ))
  calc
    _ = (L : ℝ)⁻¹ ^ 2 * (∑ j : Fin L, f j) ^ 2 := mul_pow _ _ _
    _ ≤ (L : ℝ)⁻¹ ^ 2 * ((∑ j : Fin L, f j ^ 2) * (L : ℝ)) :=
      mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
    _ = _ := by field_simp

/-- The pointwise squared transfer of (136). The b term is the
terminal adjoint difference; f and g are the state and parameter
differences in the corresponding layer. -/
theorem sq_le_of_terminal_and_two_finMeans {L : ℕ} (hL : 0 < L)
    (f g : Fin L → ℝ) {u b C : ℝ} (hu : 0 ≤ u)
    (h : u ≤ C * (b + (L : ℝ)⁻¹ * ∑ j : Fin L, (f j + g j))) :
    u ^ 2 ≤ (3 * C ^ 2) * (b ^ 2 + (L : ℝ)⁻¹ * (∑ j : Fin L, f j ^ 2) +
      (L : ℝ)⁻¹ * (∑ j : Fin L, g j ^ 2)) := by
  let F := (L : ℝ)⁻¹ * ∑ j : Fin L, f j
  let G := (L : ℝ)⁻¹ * ∑ j : Fin L, g j
  have hFG : u ≤ C * (b + F + G) := by
    simpa only [F, G, Finset.sum_add_distrib, mul_add, add_assoc] using h
  have hsq : (b + F + G) ^ 2 ≤ 3 * (b ^ 2 + F ^ 2 + G ^ 2) := by
    nlinarith only [sq_nonneg (b - F), sq_nonneg (b - G), sq_nonneg (F - G)]
  calc
    u ^ 2 ≤ (C * (b + F + G)) ^ 2 := pow_le_pow_left₀ hu hFG 2
    _ = C ^ 2 * (b + F + G) ^ 2 := mul_pow _ _ _
    _ ≤ C ^ 2 * (3 * (b ^ 2 + F ^ 2 + G ^ 2)) :=
      mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = (3 * C ^ 2) * (b ^ 2 + F ^ 2 + G ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl (sq_finMean_le_finMean_sq hL f))
        (sq_finMean_le_finMean_sq hL g)) (by positivity)

end CompositionalNetwork
