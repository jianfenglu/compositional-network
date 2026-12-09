import CompositionalNetwork.CLT.SamplingDepthWeights

/-! The deterministic depth envelope for the actual affine sampling field. -/
namespace CompositionalNetwork
open MeasureTheory Finset Set
open scoped BigOperators

variable {Ω Θ H 𝒯 : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Uniform-in-depth norm and Lipschitz estimates for the genuine field (39).
A deterministic row bound suffices; no stochastic tail is used in C.11. -/
theorem finiteSamplingField_depthBounds_native (L : ℕ+) (Ψ : 𝒯 → Fin L → Θ → H)
    (θ : Fin L → Ω → Θ) (t : 𝒯) (ω : Ω) (B : ℝ)
    (hB : 0 ≤ B) (hΨ : ∀ i, ‖Ψ t i (θ i ω)‖ ≤ B) :
    (∀ s ∈ Icc (0 : ℝ) 1,
      ‖finiteSamplingField L Ψ θ t s ω‖ ≤ Real.sqrt (L.val : ℝ) * B) ∧
    (∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖finiteSamplingField L Ψ θ t s ω - finiteSamplingField L Ψ θ t r ω‖ ≤
        Real.sqrt (L.val : ℝ) * B * |s-r|) := by
  have hL : 0 < (L.val : ℝ) := Nat.cast_pos.mpr L.pos
  have hw : 0 < Real.sqrt (L.val : ℝ) := Real.sqrt_pos.2 hL
  have hscale : (Real.sqrt (L.val : ℝ))⁻¹ * (L.val : ℝ) =
      Real.sqrt (L.val : ℝ) := by
    calc
      _ = (Real.sqrt (L.val : ℝ))⁻¹ *
            (Real.sqrt (L.val : ℝ) * Real.sqrt (L.val : ℝ)) := by
          rw [← sq, Real.sq_sqrt hL.le]
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul]
  constructor
  · intro s hs
    unfold finiteSamplingField
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hw.le)]
    calc
      _ ≤ (Real.sqrt (L.val : ℝ))⁻¹ * ∑ i : Fin L, forcingWeight L i s * B := by
        gcongr
        calc
          ‖∑ i : Fin L, forcingWeight L i s • Ψ t i (θ i ω)‖ ≤
              ∑ i : Fin L, ‖forcingWeight L i s • Ψ t i (θ i ω)‖ :=
            norm_sum_le _ _
          _ ≤ _ := by
            apply Finset.sum_le_sum
            intro i _
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (forcingWeight_nonneg L i s)]
            exact mul_le_mul_of_nonneg_left (hΨ i) (forcingWeight_nonneg L i s)
      _ ≤ _ := by
        rw [← Finset.sum_mul, sum_forcingWeight_eq_depth_mul L hs]
        rw [← mul_assoc, ← mul_assoc, hscale]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hs.2 hw.le).trans_eq (mul_one _)) hB
  · have hordered {r s : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
        (h : r ≤ s) :
        ‖finiteSamplingField L Ψ θ t s ω - finiteSamplingField L Ψ θ t r ω‖ ≤
          Real.sqrt (L.val : ℝ) * B * |s-r| := by
      unfold finiteSamplingField
      rw [← smul_sub, ← Finset.sum_sub_distrib]
      simp_rw [← sub_smul]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hw.le),
        abs_of_nonneg (sub_nonneg.2 h)]
      calc
        _ ≤ (Real.sqrt (L.val : ℝ))⁻¹ *
            ∑ i : Fin L, (forcingWeight L i s - forcingWeight L i r) * B := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hw.le)
          apply (norm_sum_le _ _).trans
          apply Finset.sum_le_sum
          intro i _
          have hi := sub_nonneg.2 (monotone_forcingWeight L i h)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hi]
          exact mul_le_mul_of_nonneg_left (hΨ i) hi
        _ = _ := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib,
              sum_forcingWeight_eq_depth_mul L hs,
              sum_forcingWeight_eq_depth_mul L hr, ← mul_sub]
          rw [← mul_assoc, ← mul_assoc, hscale]
          ring
    intro r hr s hs
    rcases le_total r s with h | h
    · exact hordered hr hs h
    · simpa only [norm_sub_rev, abs_sub_comm] using hordered hs hr h

end CompositionalNetwork
