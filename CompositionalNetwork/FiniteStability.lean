module

public import CompositionalNetwork.FiniteBounds
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.Ring

/-!
# Stability of two finite residual trajectories

Appendix B.2, equations (135) and (136). The backward recursions can use
arbitrary state inputs at each layer and distinct terminal adjoints.
-/

public section

namespace CompositionalNetwork

/-- Iterate an affine error recursion. At depth `i` each error in the prefix
has been amplified by at most `q ^ i.val`. -/
private theorem le_pow_mul_add_sum_of_step {n : ℕ} {q : ℝ} (hq : 1 ≤ q)
    (d : Fin (n + 1) → ℝ) (err : Fin n → ℝ) (herr : ∀ j, 0 ≤ err j)
    (hstep : ∀ j : Fin n, d j.succ ≤ q * d j.castSucc + err j) (i : Fin (n + 1)) :
    d i ≤ q ^ i.val * (d 0 + ∑ j, err j) := by
  let before (k : Fin (n + 1)) := Finset.univ.filter (fun j : Fin n => j.val < k.val)
  have hprefix (k : Fin (n + 1)) : d k ≤ q ^ k.val * (d 0 + ∑ j ∈ before k, err j) := by
    induction k using Fin.induction with
    | zero => simp [before]
    | succ j ih =>
      have hsucc : before j.succ = insert j (before j.castSucc) := by
        ext a
        simp only [before, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
          Finset.mem_insert, Fin.val_castSucc, Fin.ext_iff]
        omega
      have hj : j ∉ before j.castSucc := by simp [before]
      calc
        d j.succ ≤ q * d j.castSucc + err j := hstep j
        _ ≤ q * (q ^ j.val * (d 0 + ∑ a ∈ before j.castSucc, err a)) +
            q ^ (j.val + 1) * err j :=
          add_le_add (mul_le_mul_of_nonneg_left ih (zero_le_one.trans hq))
            (le_mul_of_one_le_left (herr j) (one_le_pow₀ hq))
        _ = q ^ j.succ.val * (d 0 + ∑ a ∈ before j.succ, err a) := by
          rw [hsucc, Finset.sum_insert hj, Fin.val_succ, pow_succ]
          ring
  exact (hprefix i).trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => herr j)) _)
    (pow_nonneg (zero_le_one.trans hq) _))

/-- Close a residual recursion with per-layer forcing `K * δ j / L`. -/
private theorem residual_error_le (L : ℕ+) {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (d : Fin (L.val + 1) → ℝ) (hd : 0 ≤ d 0) (δ : Fin L → ℝ) (hδ : ∀ j, 0 ≤ δ j)
    (hstep : ∀ j : Fin L, d j.succ ≤
      (1 + (L.val : ℝ)⁻¹ * C) * d j.castSucc + (L.val : ℝ)⁻¹ * K * δ j)
    (i : Fin (L.val + 1)) :
    d i ≤ (Real.exp C * max 1 K) * (d 0 + (L.val : ℝ)⁻¹ * ∑ j, δ j) := by
  let h := (L.val : ℝ)⁻¹
  let q := 1 + h * C
  let avg := h * ∑ j, δ j
  have hh : 0 ≤ h := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hq : 1 ≤ q := le_add_of_nonneg_right (mul_nonneg hh hC)
  have havg : 0 ≤ avg := mul_nonneg hh (Finset.sum_nonneg fun j _ => hδ j)
  calc
    d i ≤ q ^ i.val * (d 0 + ∑ j, h * K * δ j) :=
      le_pow_mul_add_sum_of_step hq d _ (fun j => mul_nonneg (mul_nonneg hh hK) (hδ j)) hstep i
    _ = q ^ i.val * (d 0 + K * avg) := by
      rw [← Finset.mul_sum]
      dsimp only [avg]
      ring
    _ ≤ Real.exp C * (d 0 + K * avg) :=
      mul_le_mul_of_nonneg_right (residualFactor_pow_le_exp L hC (Nat.le_of_lt_succ i.isLt))
        (add_nonneg hd (mul_nonneg hK havg))
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      rw [mul_add]
      exact add_le_add (le_mul_of_one_le_left hd (le_max_left _ _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) havg)

private theorem norm_sub_le_of_partial_bounds {X Y E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : X → Y → E) {C : ℝ}
    (hdiffX : ∀ a, Differentiable ℝ (fun z => f z a)) (hdiffY : ∀ z, Differentiable ℝ (f z))
    (hDX : ∀ z a, ‖fderiv ℝ (fun u => f u a) z‖ ≤ C) (hDY : ∀ z a, ‖fderiv ℝ (f z) a‖ ≤ C)
    (z w : X) (a b : Y) : ‖f z a - f w b‖ ≤ C * ‖z - w‖ + C * ‖a - b‖ := by
  have hz := (convex_univ : Convex ℝ (Set.univ : Set X)).norm_image_sub_le_of_norm_fderiv_le
    (fun u _ => hdiffX a u) (fun u _ => hDX u a) (Set.mem_univ w) (Set.mem_univ z)
  have ha := (convex_univ : Convex ℝ (Set.univ : Set Y)).norm_image_sub_le_of_norm_fderiv_le
    (fun u _ => hdiffY w u) (fun u _ => hDY w u) (Set.mem_univ b) (Set.mem_univ a)
  calc
    _ ≤ ‖f z a - f w a‖ + ‖f w a - f w b‖ := by
      simpa only [dist_eq_norm] using dist_triangle (f z a) (f w a) (f w b)
    _ ≤ _ := add_le_add hz ha

section Forward

variable {Z Θ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- Forward stability (135). One constant, depending only on the uniform bound on
the two partial derivatives, controls the maximum over all `L + 1` state indices. -/
theorem sup_norm_forwardState_sub_le (φ : Z → Θ → Z) {C : ℝ} (hC : 0 ≤ C)
    (hdiffZ : ∀ a, Differentiable ℝ (fun z => φ z a))
    (hdiffΘ : ∀ z, Differentiable ℝ (φ z))
    (hDz : ∀ z a, ‖fderiv ℝ (fun u => φ u a) z‖ ≤ C)
    (hDθ : ∀ z a, ‖fderiv ℝ (φ z) a‖ ≤ C)
    (L : ℕ+) (θ₁ θ₂ : Fin L → Θ) (x₁ x₂ : Z) :
    (⨆ i : Fin (L.val + 1), ‖forwardState L φ θ₁ x₁ i - forwardState L φ θ₂ x₂ i‖) ≤
      (Real.exp C * max 1 C) * (‖x₁ - x₂‖ + (L.val : ℝ)⁻¹ * ∑ j, ‖θ₁ j - θ₂ j‖) := by
  let h := (L.val : ℝ)⁻¹
  let q := 1 + h * C
  let d (i : Fin (L.val + 1)) := ‖forwardState L φ θ₁ x₁ i - forwardState L φ θ₂ x₂ i‖
  let δ (j : Fin L) := ‖θ₁ j - θ₂ j‖
  have hh : 0 ≤ h := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hstep (j : Fin L) : d j.succ ≤ q * d j.castSucc + h * C * δ j := by
    let z := forwardState L φ θ₁ x₁ j.castSucc
    let w := forwardState L φ θ₂ x₂ j.castSucc
    change ‖(z + h • φ z (θ₁ j)) - (w + h • φ w (θ₂ j))‖ ≤ _
    rw [add_sub_add_comm, ← smul_sub]
    calc
      _ ≤ ‖z - w‖ + ‖h • (φ z (θ₁ j) - φ w (θ₂ j))‖ := norm_add_le _ _
      _ ≤ ‖z - w‖ + h * (C * ‖z - w‖ + C * δ j) := by
        rw [norm_smul, Real.norm_of_nonneg hh]
        have hblock := norm_sub_le_of_partial_bounds φ hdiffZ hdiffΘ hDz hDθ z w (θ₁ j) (θ₂ j)
        exact add_le_add_right (mul_le_mul_of_nonneg_left hblock hh) _
      _ = _ := by
        change _ = (1 + h * C) * ‖z - w‖ + h * C * δ j
        ring
  exact ciSup_le (residual_error_le L hC hC d (norm_nonneg _) δ (fun _ => norm_nonneg _) hstep)

end Forward

section Adjoint

variable {Z Θ : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- Separate the perturbation of the outgoing adjoint from that of the Jacobian. -/
private theorem adjoint_step_sub_le (h : ℝ) (hh : 0 ≤ h) (A B : Z →L[ℝ] Z) (x y : Z) :
    ‖ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ Z + h • A) x -
      ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ Z + h • B) y‖ ≤
      (1 + h * ‖A‖) * ‖x - y‖ + h * ‖A - B‖ * ‖y‖ := by
  let T (J : Z →L[ℝ] Z) := ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ Z + h • J)
  have hT : ‖T A‖ ≤ 1 + h * ‖A‖ := by
    dsimp only [T]
    rw [LinearIsometryEquiv.norm_map]
    exact (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le
      (le_of_eq (by rw [norm_smul, Real.norm_of_nonneg hh])))
  have hdiff : ‖T A - T B‖ = h * ‖A - B‖ := by
    dsimp only [T]
    rw [← map_sub, LinearIsometryEquiv.norm_map, add_sub_add_left_eq_sub, ← smul_sub,
      norm_smul, Real.norm_of_nonneg hh]
  calc
    ‖T A x - T B y‖ ≤ ‖T A (x - y)‖ + ‖(T A - T B) y‖ := by
      simpa only [map_sub, ContinuousLinearMap.sub_apply, dist_eq_norm] using
        dist_triangle (T A x) (T A y) (T B y)
    _ ≤ ‖T A‖ * ‖x - y‖ + ‖T A - T B‖ * ‖y‖ :=
      add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
    _ ≤ _ := by
      rw [hdiff]
      exact add_le_add (mul_le_mul_of_nonneg_right hT (norm_nonneg (x - y))) le_rfl

/-- Adjoint stability (136) at arbitrary state inputs. Both terminal adjoints
have norm at most `M`. The constant depends only on `C` and `M`. -/
theorem sup_norm_backwardState_sub_le (φ : Z → Θ → Z) (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    {C M : ℝ} (hC : 0 ≤ C)
    (hDz : ∀ z a, ‖fderiv ℝ (fun w => φ w a) z‖ ≤ C)
    (hDzz : ∀ z a, ‖fderiv ℝ (fderiv ℝ (fun w => φ w a)) z‖ ≤ C)
    (hDθz : ∀ z a, ‖fderiv ℝ (fun b => fderiv ℝ (fun w => φ w b) z) a‖ ≤ C)
    (L : ℕ+) (u₁ u₂ : Fin L → Z) (θ₁ θ₂ : Fin L → Θ) (p₁ p₂ : Z)
    (hterm : max ‖p₁‖ ‖p₂‖ ≤ M) :
    (⨆ i : Fin (L.val + 1),
      ‖backwardState L (fun j => fderiv ℝ (fun w => φ w (θ₁ j)) (u₁ j)) p₁ i -
       backwardState L (fun j => fderiv ℝ (fun w => φ w (θ₂ j)) (u₂ j)) p₂ i‖) ≤
      (Real.exp C * max 1 (C * (Real.exp C * M))) *
        (‖p₁ - p₂‖ + (L.val : ℝ)⁻¹ * ∑ j, (‖u₁ j - u₂ j‖ + ‖θ₁ j - θ₂ j‖)) := by
  let J (z : Z) (a : Θ) := fderiv ℝ (fun w => φ w a) z
  have hJz (a : Θ) : Differentiable ℝ (fun z => J z a) := by
    have hs : ContDiff ℝ 2 (fun z => φ z a) := hφ.comp (contDiff_id.prodMk contDiff_const)
    exact (hs.fderiv_right (m := 1) (by decide)).differentiable_one
  have hJa (z : Z) : Differentiable ℝ (J z) := by
    have hs : ContDiff ℝ 2 (Function.uncurry (fun (a : Θ) (w : Z) => φ w a)) :=
      hφ.comp (contDiff_snd.prodMk contDiff_fst)
    exact (hs.fderiv (n := 1) (g := fun _ => z) contDiff_const (by decide)).differentiable_one
  let A (j : Fin L) := J (u₁ j) (θ₁ j)
  let B (j : Fin L) := J (u₂ j) (θ₂ j)
  let δ (j : Fin L) := ‖u₁ j - u₂ j‖ + ‖θ₁ j - θ₂ j‖
  have hδ j : 0 ≤ δ j := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hAB (j : Fin L) : ‖A j - B j‖ ≤ C * δ j := by
    simpa only [A, B, δ, mul_add] using
      norm_sub_le_of_partial_bounds J hJz hJa hDzz hDθz (u₁ j) (u₂ j) (θ₁ j) (θ₂ j)
  let h := (L.val : ℝ)⁻¹
  let P := Real.exp C * M
  let K := C * P
  let d (i : Fin (L.val + 1)) := ‖backwardState L A p₁ i - backwardState L B p₂ i‖
  have hh : 0 ≤ h := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hp₂ : ‖p₂‖ ≤ M := (le_max_right _ _).trans hterm
  have hP : 0 ≤ P := mul_nonneg (Real.exp_nonneg _) ((norm_nonneg _).trans hp₂)
  have hstep (j : Fin L) : d j.castSucc ≤ (1 + h * C) * d j.succ + h * K * δ j := by
    let x := backwardState L A p₁ j.succ
    let y := backwardState L B p₂ j.succ
    have hy : ‖y‖ ≤ P := (norm_backwardState_le_exp L hC B
      (fun k => hDz _ _) p₂ j.succ).trans (mul_le_mul_of_nonneg_left hp₂ (Real.exp_nonneg _))
    dsimp only [d]
    rw [backwardState_castSucc, backwardState_castSucc]
    calc
      _ ≤ (1 + h * ‖A j‖) * ‖x - y‖ + h * ‖A j - B j‖ * ‖y‖ :=
        adjoint_step_sub_le h hh _ _ x y
      _ ≤ (1 + h * C) * ‖x - y‖ + h * (C * δ j) * P :=
        add_le_add (mul_le_mul_of_nonneg_right
          (add_le_add_right (mul_le_mul_of_nonneg_left (hDz _ _) hh) _) (norm_nonneg _))
          (mul_le_mul (mul_le_mul_of_nonneg_left (hAB j) hh) hy (norm_nonneg _)
            (mul_nonneg hh (mul_nonneg hC (hδ j))))
      _ = _ := by
        dsimp only [x, y, K]
        ring
  -- Reverse the state and layer indices together to iterate from the terminal value.
  have hrev (j : Fin L) : d j.succ.rev ≤
      (1 + h * C) * d j.castSucc.rev + h * K * δ j.rev := by
    simpa only [Fin.rev_succ, Fin.rev_castSucc] using hstep j.rev
  apply ciSup_le
  intro i
  have hi := residual_error_le L hC (mul_nonneg hC hP) (fun k => d k.rev) (norm_nonneg _)
    (fun j => δ j.rev) (fun j => hδ _) hrev i.rev
  have hsum : (∑ j : Fin L, δ j.rev) = ∑ j, δ j := Equiv.sum_comp Fin.revPerm δ
  simpa only [Fin.rev_rev, Fin.rev_zero, hsum, d, backwardState_last, K, P, δ] using hi

end Adjoint

end CompositionalNetwork
