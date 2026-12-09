module

public import CompositionalNetwork.FiniteStability
public import CompositionalNetwork.LLN.ParameterCouplingSquareTransfer
public import CompositionalNetwork.ContinuumRegularity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Pointwise square transfer using the exact finite recurrences
Appendix B.4 (158) and (160) before taking the initialization expectation.
The generic backward transfer is also applicable to the intermediate
adjoint in Appendix B.3, with the same parameters in both trajectories.
-/

@[expose] public section

open scoped BigOperators NNReal

namespace CompositionalNetwork

variable {Z Θ : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- The pointwise counterpart of the initialization-averaged A_L(t). -/
noncomputable def parameterCouplingSampleMeanSquare (L : ℕ+) (θ₁ θ₂ : Fin L → Θ) : ℝ :=
  (L.val : ℝ)⁻¹ * ∑ j : Fin L, ‖θ₁ j - θ₂ j‖ ^ 2

omit [CompleteSpace Z] in
/-- The square transfer from (135) for two finite networks with the
same input state, uniformly over the entire layer index. -/
theorem forwardState_sameInput_sq_sub_le_parameterMean
    (L : ℕ+) {φ : Z → Θ → Z} {K : ℝ≥0} (h : ContinuumResidualRegularity φ K)
    (θ₁ θ₂ : Fin L → Θ) (x : Z) (i : Fin (L.val + 1)) :
    ‖forwardState L φ θ₁ x i - forwardState L φ θ₂ x i‖ ^ 2 ≤
      (Real.exp K * max 1 (K : ℝ)) ^ 2 * parameterCouplingSampleMeanSquare L θ₁ θ₂ := by
  have hDZ (a : Θ) : Differentiable ℝ (fun z => φ z a) :=
    ((h.smooth.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.comp
      (differentiable_id.prodMk (differentiable_const (c := a))))
  have hDΘ (z : Z) : Differentiable ℝ (φ z) :=
    ((h.smooth.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.comp
      ((differentiable_const (c := z)).prodMk differentiable_id))
  have hNorm := (le_ciSup (Finite.bddAbove_range (fun i : Fin (L.val + 1) =>
      ‖forwardState L φ θ₁ x i - forwardState L φ θ₂ x i‖)) i).trans
    (sup_norm_forwardState_sub_le φ K.coe_nonneg hDZ hDΘ h.state_bound h.parameter_bound L θ₁ θ₂ x x)
  have hSq := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  simp only [sub_self, norm_zero, zero_add] at hSq
  refine hSq.trans ((mul_pow _ _ _).le.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)))
  exact sq_finMean_le_finMean_sq L.property (fun j => ‖θ₁ j - θ₂ j‖)

/-- Squared form of (136) for the original discrete adjoint recurrence
with arbitrary incoming state arrays and terminal values. -/
theorem backwardState_sq_sub_le_terminal_state_parameter
    (L : ℕ+) {φ : Z → Θ → Z} {K : ℝ≥0} (h : ContinuumResidualRegularity φ K)
    (hZZ : ∀ z a, ‖fderiv ℝ (fun x => continuumStatePartial φ x a) z‖ ≤ (K : ℝ))
    (hZΘ : ∀ z a, ‖fderiv ℝ (continuumStatePartial φ z) a‖ ≤ (K : ℝ))
    (u₁ u₂ : Fin L → Z) (θ₁ θ₂ : Fin L → Θ) (p₁ p₂ : Z)
    {M : ℝ} (hTerm : max ‖p₁‖ ‖p₂‖ ≤ M) (i : Fin (L.val + 1)) :
    let C := Real.exp K * max 1 ((K : ℝ) * (Real.exp K * M))
    ‖backwardState L (fun j => continuumStatePartial φ (u₁ j) (θ₁ j)) p₁ i -
      backwardState L (fun j => continuumStatePartial φ (u₂ j) (θ₂ j)) p₂ i‖ ^ 2 ≤
      (3 * C ^ 2) * (‖p₁ - p₂‖ ^ 2 + (L.val : ℝ)⁻¹ * (∑ j : Fin L, ‖u₁ j - u₂ j‖ ^ 2) +
        parameterCouplingSampleMeanSquare L θ₁ θ₂) := by
  intro C
  let F (j : Fin (L.val + 1)) :=
    ‖backwardState L (fun k => continuumStatePartial φ (u₁ k) (θ₁ k)) p₁ j -
     backwardState L (fun k => continuumStatePartial φ (u₂ k) (θ₂ k)) p₂ j‖
  have hB := (le_ciSup (Finite.bddAbove_range F) i).trans
    (sup_norm_backwardState_sub_le φ h.smooth K.coe_nonneg h.state_bound hZZ hZΘ
      L u₁ u₂ θ₁ θ₂ p₁ p₂ hTerm)
  exact sq_le_of_terminal_and_two_finMeans L.property (fun j => ‖u₁ j - u₂ j‖)
    (fun j => ‖θ₁ j - θ₂ j‖) (norm_nonneg _) hB

/-- Pointwise deterministic (160), before taking an expectation. The
terminal residuals have the same data label so their difference is the
terminal forward discrepancy. -/
theorem networkAdjoint_sameData_sq_sub_le_parameterMean
    (L : ℕ+) {φ : Z → Θ → Z} {K : ℝ≥0} (h : ContinuumResidualRegularity φ K)
    (hZZ : ∀ z a, ‖fderiv ℝ (fun x => continuumStatePartial φ x a) z‖ ≤ (K : ℝ))
    (hZΘ : ∀ z a, ‖fderiv ℝ (continuumStatePartial φ z) a‖ ≤ (K : ℝ))
    (θ₁ θ₂ : Fin L → Θ) (x y : Z)
    {M : ℝ} (hM : max ‖networkOutput L φ θ₁ x - y‖ ‖networkOutput L φ θ₂ x - y‖ ≤ M)
    (i : Fin (L.val + 1)) :
    let hd := fun a => ((h.smooth.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.comp
      (differentiable_id.prodMk (differentiable_const (c := a))))
    let Cq := Real.exp K * max 1 (K : ℝ)
    let Cp := Real.exp K * max 1 ((K : ℝ) * (Real.exp K * M))
    ‖networkAdjoint L φ hd θ₁ x y i - networkAdjoint L φ hd θ₂ x y i‖ ^ 2 ≤
      (3 * Cp ^ 2 * (2 * Cq ^ 2 + 1)) * parameterCouplingSampleMeanSquare L θ₁ θ₂ := by
  intro hd Cq Cp
  let u₁ (j : Fin L) := forwardState L φ θ₁ x j.castSucc
  let u₂ (j : Fin L) := forwardState L φ θ₂ x j.castSucc
  let p₁ := networkOutput L φ θ₁ x - y
  let p₂ := networkOutput L φ θ₂ x - y
  let A := parameterCouplingSampleMeanSquare L θ₁ θ₂
  have hF (j : Fin (L.val + 1)) : ‖forwardState L φ θ₁ x j - forwardState L φ θ₂ x j‖ ^ 2 ≤ Cq ^ 2 * A :=
    forwardState_sameInput_sq_sub_le_parameterMean L h θ₁ θ₂ x j
  have hTerminal : ‖p₁ - p₂‖ ^ 2 ≤ Cq ^ 2 * A := by
    have hEq : p₁ - p₂ = forwardState L φ θ₁ x (Fin.last L) - forwardState L φ θ₂ x (Fin.last L) := by
      dsimp only [p₁, p₂, networkOutput]
      abel
    rw [hEq]
    exact hF _
  have hSum : (L.val : ℝ)⁻¹ * (∑ j : Fin L, ‖u₁ j - u₂ j‖ ^ 2) ≤ Cq ^ 2 * A := by
    have ht : (∑ j : Fin L, ‖u₁ j - u₂ j‖ ^ 2) ≤ ∑ _j : Fin L, Cq ^ 2 * A :=
      Finset.sum_le_sum (fun j _ => hF j.castSucc)
    have hLr : 0 < (L.val : ℝ) := Nat.cast_pos.mpr L.property
    calc
      _ ≤ (L.val : ℝ)⁻¹ * (∑ _j : Fin L, Cq ^ 2 * A) :=
        mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hLr.le)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hLr.ne', one_mul]
  have hP := backwardState_sq_sub_le_terminal_state_parameter L h hZZ hZΘ u₁ u₂ θ₁ θ₂ p₁ p₂ hM i
  change ‖networkAdjoint L φ hd θ₁ x y i - networkAdjoint L φ hd θ₂ x y i‖ ^ 2 ≤
    (3 * Cp ^ 2) * (‖p₁ - p₂‖ ^ 2 + (L.val : ℝ)⁻¹ * (∑ j : Fin L, ‖u₁ j - u₂ j‖ ^ 2) + A) at hP
  calc
    _ ≤ _ := hP
    _ ≤ (3 * Cp ^ 2) * (Cq ^ 2 * A + Cq ^ 2 * A + A) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hTerminal hSum) le_rfl) (by positivity)
    _ = _ := by ring

end CompositionalNetwork
