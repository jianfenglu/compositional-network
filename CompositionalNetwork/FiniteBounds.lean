module

public import CompositionalNetwork.Finite
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform bounds for the discrete forward and backward states

Growth estimates used in Remark 2.4 and Appendix B.2, equation (131).
-/

public section

namespace CompositionalNetwork

variable {Z Θ : Type*} [NormedAddCommGroup Z]

/-- At most `L` residual steps with factor `1 + C/L` amplify a perturbation by at most `exp C`. -/
theorem residualFactor_pow_le_exp (L : ℕ+) {C : ℝ} (hC : 0 ≤ C)
    {k : ℕ} (hk : k ≤ L.val) : (1 + (L.val : ℝ)⁻¹ * C) ^ k ≤ Real.exp C := by
  have hL : (0 : ℝ) < L.val := by exact_mod_cast L.property
  let r := (L.val : ℝ)⁻¹ * C
  have hr : 0 ≤ r := mul_nonneg (inv_nonneg.mpr hL.le) hC
  change (1 + r) ^ k ≤ Real.exp C
  calc
    (1 + r) ^ k ≤ (1 + r) ^ L.val :=
      pow_le_pow_right₀ (le_add_of_nonneg_right hr) hk
    _ ≤ (Real.exp r) ^ L.val :=
      pow_le_pow_left₀ (by positivity) (by simpa only [add_comm] using Real.add_one_le_exp r) _
    _ = Real.exp C := by
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp [r]
      field_simp

section Forward

variable [NormedSpace ℝ Z]

/-- A block vanishing at zero grows at most linearly in the state when its
state derivative is bounded, uniformly in the parameter. -/
theorem norm_block_le (φ : Z → Θ → Z) {C : ℝ} (hzero : ∀ a, φ 0 a = 0)
    (hdiff : ∀ a, Differentiable ℝ (fun z => φ z a))
    (hderiv : ∀ z a, ‖fderiv ℝ (fun u => φ u a) z‖ ≤ C) (z : Z) (a : Θ) :
    ‖φ z a‖ ≤ C * ‖z‖ := by
  have h := (convex_univ : Convex ℝ (Set.univ : Set Z)).norm_image_sub_le_of_norm_fderiv_le
    (fun u _ => hdiff a u) (fun u _ => hderiv u a) (Set.mem_univ (0 : Z)) (Set.mem_univ z)
  simpa only [hzero, sub_zero] using h

/-- Iteration of the one-step growth estimate at each of the `L + 1` state indices. -/
theorem norm_forwardState_le_pow (L : ℕ+) (φ : Z → Θ → Z) (θ : Fin L → Θ)
    (z₀ : Z) {C : ℝ} (hC : 0 ≤ C) (hgrowth : ∀ z a, ‖φ z a‖ ≤ C * ‖z‖)
    (i : Fin (L.val + 1)) :
    ‖forwardState L φ θ z₀ i‖ ≤ (1 + (L.val : ℝ)⁻¹ * C) ^ i.val * ‖z₀‖ := by
  have hInv : 0 ≤ (L.val : ℝ)⁻¹ := by positivity
  induction i using Fin.induction with
  | zero => simp
  | succ j ih =>
    let z := forwardState L φ θ z₀ j.castSucc
    calc
      ‖forwardState L φ θ z₀ j.succ‖ ≤ ‖z‖ + ‖(L.val : ℝ)⁻¹ • φ z (θ j)‖ :=
        norm_add_le _ _
      _ ≤ ‖z‖ + (L.val : ℝ)⁻¹ * (C * ‖z‖) := by
        rw [norm_smul, Real.norm_of_nonneg hInv]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (hgrowth z (θ j)) hInv) _
      _ = (1 + (L.val : ℝ)⁻¹ * C) * ‖z‖ := by ring
      _ ≤ (1 + (L.val : ℝ)⁻¹ * C) *
          ((1 + (L.val : ℝ)⁻¹ * C) ^ j.val * ‖z₀‖) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (1 + (L.val : ℝ)⁻¹ * C) ^ j.succ.val * ‖z₀‖ := by
        rw [Fin.val_succ, pow_succ]
        ring

/-- Forward half of (131), pointwise in the state index. The same constant
works at every positive depth and for every parameter vector. -/
theorem norm_forwardState_le_exp (φ : Z → Θ → Z) {C : ℝ} (hC : 0 ≤ C)
    (hzero : ∀ a, φ 0 a = 0) (hdiff : ∀ a, Differentiable ℝ (fun z => φ z a))
    (hderiv : ∀ z a, ‖fderiv ℝ (fun u => φ u a) z‖ ≤ C)
    (L : ℕ+) (θ : Fin L → Θ) (z₀ : Z) (i : Fin (L.val + 1)) :
    ‖forwardState L φ θ z₀ i‖ ≤ Real.exp C * ‖z₀‖ := by
  exact (norm_forwardState_le_pow L φ θ z₀ hC (norm_block_le φ hzero hdiff hderiv) i).trans
    (mul_le_mul_of_nonneg_right (residualFactor_pow_le_exp L hC (Nat.le_of_lt_succ i.isLt))
      (norm_nonneg _))

end Forward

section Adjoint

variable [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- Backward half of (131). This applies also to Jacobians evaluated at
arbitrary states, as in the intermediate backward process in Appendix B.3. -/
theorem norm_backwardState_le_exp (L : ℕ+) {C : ℝ} (hC : 0 ≤ C)
    (J : Fin L → Z →L[ℝ] Z) (hJ : ∀ j, ‖J j‖ ≤ C) (terminal : Z)
    (i : Fin (L.val + 1)) : ‖backwardState L J terminal i‖ ≤ Real.exp C * ‖terminal‖ := by
  let q := 1 + (L.val : ℝ)⁻¹ * C
  have hInv : 0 ≤ (L.val : ℝ)⁻¹ := by positivity
  have hq : 0 ≤ q := by
    dsimp [q]
    positivity
  have hstep (j : Fin L) :
      ‖ContinuousLinearMap.id ℝ Z + (L.val : ℝ)⁻¹ • J j‖ ≤ q := calc
    _ ≤ ‖ContinuousLinearMap.id ℝ Z‖ + ‖(L.val : ℝ)⁻¹ • J j‖ := norm_add_le _ _
    _ ≤ q := by
      rw [norm_smul, Real.norm_of_nonneg hInv]
      exact add_le_add ContinuousLinearMap.norm_id_le (mul_le_mul_of_nonneg_left (hJ j) hInv)
  have hgeom (k : Fin (L.val + 1)) :
      ‖backwardState L J terminal k‖ ≤ q ^ (L.val - k.val) * ‖terminal‖ := by
    induction k using Fin.reverseInduction with
    | last => simp
    | cast j ih =>
      let A := ContinuousLinearMap.id ℝ Z + (L.val : ℝ)⁻¹ • J j
      let p := backwardState L J terminal j.succ
      have hj := j.isLt
      have hexp : L.val - j.castSucc.val = (L.val - j.succ.val) + 1 := by
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
      calc
        ‖backwardState L J terminal j.castSucc‖ ≤ ‖ContinuousLinearMap.adjoint A‖ * ‖p‖ := by
          rw [backwardState_castSucc]
          exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ q * ‖p‖ := by
          rw [LinearIsometryEquiv.norm_map]
          exact mul_le_mul_of_nonneg_right (hstep j) (norm_nonneg _)
        _ ≤ q * (q ^ (L.val - j.succ.val) * ‖terminal‖) := mul_le_mul_of_nonneg_left ih hq
        _ = q ^ (L.val - j.castSucc.val) * ‖terminal‖ := by
          rw [hexp, pow_succ]
          ring
  exact (hgeom i).trans (mul_le_mul_of_nonneg_right
    (residualFactor_pow_le_exp L hC (Nat.sub_le _ _)) (norm_nonneg _))

/-- The explicit bound for the network adjoint displayed in Remark 2.4.
For a data pair `(x, y)`, take `z₀ = V x`. -/
theorem norm_networkAdjoint_le (φ : Z → Θ → Z) {C : ℝ} (hC : 0 ≤ C)
    (hzero : ∀ a, φ 0 a = 0) (hdiff : ∀ a, Differentiable ℝ (fun z => φ z a))
    (hderiv : ∀ z a, ‖fderiv ℝ (fun u => φ u a) z‖ ≤ C)
    (L : ℕ+) (θ : Fin L → Θ) (z₀ y : Z) (i : Fin (L.val + 1)) :
    ‖networkAdjoint L φ hdiff θ z₀ y i‖ ≤ Real.exp C * (Real.exp C * ‖z₀‖ + ‖y‖) := by
  apply (norm_backwardState_le_exp L hC _ (fun j => hderiv _ (θ j)) _ i).trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg C)
  exact (norm_sub_le _ _).trans (add_le_add_left
    (norm_forwardState_le_exp φ hC hzero hdiff hderiv L θ z₀ (Fin.last L)) _)

end Adjoint

end CompositionalNetwork
