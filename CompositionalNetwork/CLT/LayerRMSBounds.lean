import CompositionalNetwork.CLT.LayerRMSTimeIntegral

/-! Componentwise velocities convert to the exact layer RMS norm without
a dimension factor. -/

namespace CompositionalNetwork.CLT

open scoped ENNReal

variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

/-- The bound fed into (281): multiplying one source by its coefficient,
the uniform forward/adjoint error, and the genuine RMS residual. -/
theorem layerRMS_of_componentwise_bound
    (L : ℕ+) (v : PiLp 2 (fun _ : Fin L => E)) (e : PiLp 2 (fun _ : Fin L => F))
    (r : PiLp 2 (fun _ : Fin L => G)) {A b : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b)
    (h : ∀ j : Fin L, ‖v j‖ ≤ A * ‖e j‖ + b + ‖r j‖) :
    layerRMS L v ≤ A * layerRMS L e + b + layerRMS L r := by
  let ep : PiLp 2 (fun _ : Fin L => ℝ) := WithLp.toLp 2 (fun j => ‖e j‖)
  let bp : PiLp 2 (fun _ : Fin L => ℝ) := WithLp.toLp 2 (fun _ => b)
  let rp : PiLp 2 (fun _ : Fin L => ℝ) := WithLp.toLp 2 (fun j => ‖r j‖)
  let w := A • ep + bp + rp
  have he : ‖ep‖ = ‖e‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    change Real.sqrt (∑ j : Fin L, ‖‖e j‖‖ ^ 2) = _
    simp
  have hr : ‖rp‖ = ‖r‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    change Real.sqrt (∑ j : Fin L, ‖‖r j‖‖ ^ 2) = _
    simp
  have hbp : ‖bp‖ = Real.sqrt (L.val : ℝ) * b := by
    rw [PiLp.norm_eq_of_L2]
    change Real.sqrt (∑ _ : Fin L, ‖b‖ ^ 2) = _
    rw [Real.norm_eq_abs, abs_of_nonneg hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hb]
  have hvw : ‖v‖ ≤ ‖w‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
    have hw : ‖v j‖ ≤ ‖w j‖ := by
      change ‖v j‖ ≤ ‖A * ‖e j‖ + b + ‖r j‖‖
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact h j
    exact pow_le_pow_left₀ (norm_nonneg _) hw 2
  have hW : ‖w‖ ≤ A*‖e‖ + Real.sqrt (L.val : ℝ)*b + ‖r‖ := by
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans_eq ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hA, he, hbp, hr]
  let δ := (Real.sqrt (L.val : ℝ))⁻¹
  have hd : 0 ≤ δ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hδ : δ * Real.sqrt (L.val : ℝ) = 1 := by
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr L.pos)).ne'
  change δ * ‖v‖ ≤ A * (δ * ‖e‖) + b + δ * ‖r‖
  calc
    _ ≤ δ * (A * ‖e‖ + Real.sqrt (L.val : ℝ) * b + ‖r‖) :=
      mul_le_mul_of_nonneg_left (hvw.trans hW) hd
    _ = A * (δ * ‖e‖) + (δ * Real.sqrt (L.val : ℝ)) * b + δ * ‖r‖ := by ring
    _ = _ := by rw [hδ, one_mul]

end CompositionalNetwork.CLT
