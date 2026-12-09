import CompositionalNetwork.CLT.TriangularGronwall

/-! Uniform constants in the finite-depth triangle (267),(274), and the
affine interpolation step from the revised Lemma 4.4 proof. -/

namespace CompositionalNetwork.CLT

open scoped BigOperators

set_option maxHeartbeats 1200000 in
/-- A forward strict-prefix and a backward strict-suffix system have
uniform bounds in the single parameter RMS and the residual budget.
The two layer sums use the same width, not an independent resampling. -/
theorem finiteGridTriangle_le
    (G H : ℕ → ℝ) {L : ℕ} (hL : 0 < L) {C Q ε : ℝ}
    (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hε : 0 ≤ ε)
    (hG₀ : ∀ k ≤ L, 0 ≤ G k) (hH₀ : ∀ k ≤ L, 0 ≤ H k)
    (hG : ∀ k ≤ L, G k ≤ C * Q + ε + (C / L) * ∑ j ∈ Finset.range k, G j)
    (hH : ∀ k ≤ L, H k ≤ G L + (C / L) * (∑ j ∈ Finset.Ico k L, H (j+1)) +
      (C / L) * (∑ j ∈ Finset.Ico k L, G j) + C * Q + ε) :
    let A := Real.exp C * (C+1)
    let B := Real.exp C * (1+C) * (A+1)
    (∀ k ≤ L, G k ≤ A * (Q+ε)) ∧ (∀ k ≤ L, H k ≤ B * (Q+ε)) := by
  intro A B
  let a := C / (L : ℝ)
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  have ha : 0 ≤ a := div_nonneg hC hl.le
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hW : 0 ≤ Q+ε := add_nonneg hQ hε
  have haL : a * (L : ℝ) = C := div_mul_cancel₀ C hl.ne'
  have hBase : C * Q + ε ≤ (C+1) * (Q+ε) := by
    calc
      _ ≤ C * Q + ε + (C * ε + Q) := le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  have hExp (k : ℕ) (hk : k ≤ L) : Real.exp (a * k) ≤ Real.exp C :=
    Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (by exact_mod_cast hk) ha).trans_eq haL)
  have hf (k : ℕ) (hk : k ≤ L) : G k ≤ A * (Q+ε) := by
    calc
      _ ≤ (C*Q+ε) * Real.exp (a * k) := strictPrefix_gronwall G ha hG₀ hG k hk
      _ ≤ ((C+1)*(Q+ε)) * Real.exp C :=
        mul_le_mul hBase (hExp k hk) (Real.exp_nonneg _) (by positivity)
      _ = _ := by dsimp [A]; ring
  let b := (1+C) * (A+1) * (Q+ε)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hs (k : ℕ) (hk : k ≤ L) : H k ≤ b + a * ∑ j ∈ Finset.Ico k L, H (j+1) := by
    have hz : (∑ j ∈ Finset.Ico k L, G j) ≤ (L : ℝ) * (A * (Q+ε)) := by
      calc
        _ ≤ ∑ _j ∈ Finset.Ico k L, A * (Q+ε) :=
          Finset.sum_le_sum (fun j hj => hf j (Finset.mem_Ico.mp hj).2.le)
        _ = ((L-k : ℕ) : ℝ) * (A * (Q+ε)) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le L k) (mul_nonneg hA hW)
    calc
      _ ≤ G L + a * (∑ j ∈ Finset.Ico k L, H (j+1)) +
        a * (∑ j ∈ Finset.Ico k L, G j) + C * Q + ε := hH k hk
      _ ≤ A * (Q+ε) + a * (∑ j ∈ Finset.Ico k L, H (j+1)) +
        a * ((L : ℝ) * (A * (Q+ε))) + C * Q + ε :=
        add_le_add (add_le_add (add_le_add (add_le_add (hf L le_rfl) le_rfl)
          (mul_le_mul_of_nonneg_left hz ha)) le_rfl) le_rfl
      _ ≤ b + a * ∑ j ∈ Finset.Ico k L, H (j+1) := by
        rw [← mul_assoc a (L : ℝ), haL]
        dsimp [b]
        calc
          _ = (1+C)*A*(Q+ε) + a*(∑ j ∈ Finset.Ico k L, H (j+1)) + (C*Q+ε) := by ring
          _ ≤ (1+C)*A*(Q+ε) + a*(∑ j ∈ Finset.Ico k L, H (j+1)) + ((C+1)*(Q+ε)) :=
            add_le_add le_rfl hBase
          _ = _ := by ring
  refine ⟨hf, ?_⟩
  intro k hk
  calc
    _ ≤ b * Real.exp (a * ((L-k : ℕ) : ℝ)) := strictSuffix_gronwall H ha hH₀ hs k hk
    _ ≤ b * Real.exp C := mul_le_mul_of_nonneg_left (hExp (L-k) (Nat.sub_le L k)) hb
    _ = _ := by dsimp [b, B]; ring

/-- The usual deterministic extension from neighboring grid points to
the genuine affine interpolation at an arbitrary depth. -/
theorem affineInterpolation_error_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u₀ u₁ w₀ w₁ w : E) {lam D η : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (he₀ : ‖u₀-w₀‖ ≤ D) (he₁ : ‖u₁-w₁‖ ≤ D)
    (hw₀ : ‖w₀-w‖ ≤ η) (hw₁ : ‖w₁-w‖ ≤ η) :
    ‖(1-lam) • u₀ + lam • u₁ - w‖ ≤ D + η := by
  have hv : (1-lam) • u₀ + lam • u₁ - w = (1-lam) • (u₀-w) + lam • (u₁-w) := by
    calc
      _ = (1-lam) • u₀ + lam • u₁ - ((1-lam) • w + lam • w) := by
        rw [← add_smul, sub_add_cancel, one_smul]
      _ = _ := by simp only [smul_sub]; abel
  rw [hv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hlam₁), abs_of_nonneg hlam₀]
  have h0 : ‖u₀-w‖ ≤ D+η := (norm_sub_le_norm_sub_add_norm_sub u₀ w₀ w).trans (add_le_add he₀ hw₀)
  have h1 : ‖u₁-w‖ ≤ D+η := (norm_sub_le_norm_sub_add_norm_sub u₁ w₁ w).trans (add_le_add he₁ hw₁)
  calc
    _ ≤ (1-lam) * (D+η) + lam * (D+η) :=
      add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hlam₁)) (mul_le_mul_of_nonneg_left h1 hlam₀)
    _ = _ := by ring

end CompositionalNetwork.CLT
