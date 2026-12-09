module

public import CompositionalNetwork.LLN.Quadrature
public import Mathlib.Data.PNat.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The exact continuum-to-Euler depth interface at fixed training time

Equations (6), (14), (17), (114), and (126) of the pinned manuscript.
The averaged field and the solved depth path are explicit inputs: this
module proves the local Euler defect without claiming Proposition 2.5.
-/

namespace CompositionalNetwork

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E]

/-- Physical depth j/L at all L+1 nodes, including both endpoints. -/
noncomputable def llnDepthGrid (L : ℕ+) (j : Fin (L.val + 1)) : ℝ :=
  (j.val : ℝ) / (L.val : ℝ)

@[simp] theorem llnDepthGrid_zero (L : ℕ+) : llnDepthGrid L 0 = 0 := by
  simp [llnDepthGrid]

theorem llnDepthGrid_mem_unitInterval (L : ℕ+) (j : Fin (L.val + 1)) :
    llnDepthGrid L j ∈ Icc (0 : ℝ) 1 := by
  have hL : 0 < (L.val : ℝ) := by exact_mod_cast L.pos
  have hj : (j.val : ℝ) ≤ (L.val : ℝ) := by
    exact_mod_cast Nat.le_of_lt_succ j.isLt
  exact ⟨div_nonneg (Nat.cast_nonneg _) hL.le, (div_le_one hL).2 hj⟩

theorem llnDepthGrid_succ_sub_castSucc (L : ℕ+) (i : Fin L) :
    llnDepthGrid L i.succ - llnDepthGrid L i.castSucc = (L.val : ℝ)⁻¹ := by
  push_cast [llnDepthGrid, Fin.val_succ, Fin.val_castSucc]
  ring

theorem llnDepthGrid_castSucc_le_succ (L : ℕ+) (i : Fin L) :
    llnDepthGrid L i.castSucc ≤ llnDepthGrid L i.succ := by
  apply sub_nonneg.mp
  rw [llnDepthGrid_succ_sub_castSucc]
  positivity

/-- The two exact depth variations in B.1: changing the state at
fixed depth, then changing the averaged law at a fixed state. -/
theorem norm_averagedDepthIntegrand_sub_le
    (A : ℝ → E → E) (q : ℝ → E) {C D K M : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hAstate : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x y, ‖A s x - A s y‖ ≤ C * ‖x - y‖)
    (hAdepth : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
      ‖A r x - A s x‖ ≤ D * |r - s| * ‖x‖)
    (hqLip : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖q r - q s‖ ≤ K * |r - s|)
    (hqBound : ∀ s ∈ Icc (0 : ℝ) 1, ‖q s‖ ≤ M)
    {r s : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖A r (q r) - A s (q s)‖ ≤ (C * K + D * M) * |r - s| := by
  calc
    _ ≤ ‖A r (q r) - A r (q s)‖ + ‖A r (q s) - A s (q s)‖ := by
      simpa only [dist_eq_norm] using dist_triangle (A r (q r)) (A r (q s)) (A s (q s))
    _ ≤ C * ‖q r - q s‖ + D * |r - s| * ‖q s‖ :=
      add_le_add (hAstate r hr _ _) (hAdepth r hr s hs _)
    _ ≤ C * (K * |r - s|) + D * |r - s| * M :=
      add_le_add (mul_le_mul_of_nonneg_left (hqLip r hr s hs) hC)
        (mul_le_mul_of_nonneg_left (hqBound s hs) (mul_nonneg hD (abs_nonneg _)))
    _ = _ := by ring

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- The true left Euler defect follows from the continuum integral
increment and the literal grid spacing, with no extra time regularity
or expected-sup estimate. -/
theorem norm_averagedDepthEuler_defect_le
    (L : ℕ+) (A : ℝ → E → E) (q : ℝ → E) {B : ℝ} (hB : 0 ≤ B)
    (hLip : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖A r (q r) - A s (q s)‖ ≤ B * |r - s|)
    (hODE : ∀ i : Fin L, q (llnDepthGrid L i.succ) - q (llnDepthGrid L i.castSucc) =
      ∫ r in llnDepthGrid L i.castSucc..llnDepthGrid L i.succ, A r (q r))
    (i : Fin L) :
    ‖(L.val : ℝ)⁻¹ • A (llnDepthGrid L i.castSucc) (q (llnDepthGrid L i.castSucc)) -
      (q (llnDepthGrid L i.succ) - q (llnDepthGrid L i.castSucc))‖ ≤
        B * ((L.val : ℝ)⁻¹) ^ 2 := by
  let a := llnDepthGrid L i.castSucc
  let b := llnDepthGrid L i.succ
  have ha : a ∈ Icc (0 : ℝ) 1 := llnDepthGrid_mem_unitInterval L i.castSucc
  have hb : b ∈ Icc (0 : ℝ) 1 := llnDepthGrid_mem_unitInterval L i.succ
  have hab : a ≤ b := llnDepthGrid_castSucc_le_succ L i
  have hcell : Icc a b ⊆ Icc (0 : ℝ) 1 := by
    intro r hr
    exact ⟨ha.1.trans hr.1, hr.2.trans hb.2⟩
  let F : ℝ → E := fun r => A r (q r)
  have hF : LipschitzOnWith ⟨B, hB⟩ F (Icc (0 : ℝ) 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro r hr s hs
    simpa only [dist_eq_norm, Real.norm_eq_abs] using hLip r hr s hs
  have hInt : IntervalIntegrable F volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab (hF.continuousOn.mono hcell)
  have hLocal : ∀ r ∈ Icc a b, ‖F r - F a‖ ≤ B * (r - a) := by
    intro r hr
    simpa only [abs_of_nonneg (sub_nonneg.mpr hr.1)] using hLip r (hcell hr) a ha
  have H := norm_depthIntegral_sub_left_le F hab hB hInt hLocal
  have hStep : b - a = (L.val : ℝ)⁻¹ := llnDepthGrid_succ_sub_castSucc L i
  rw [hStep, norm_sub_rev] at H
  rw [hODE i]
  exact H

end CompositionalNetwork
