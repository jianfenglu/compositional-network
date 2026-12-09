import CompositionalNetwork.CLT.NativeFiniteFluctuation

/-! Scale the literal C.7 cell quadrature by the CLT normalization. -/
namespace CompositionalNetwork
open Set MeasureTheory
open scoped NNReal Interval

/-- In the actual left-cell comparators a depth Lipschitz drift contributes
at most (B/L) after scaling by (sqrt L). -/
theorem norm_scaledFluctuationCellDefect_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : ℕ+) (F : ℝ → E) {B : ℝ} (hB : 0 ≤ B)
    (hLip : ∀ r ∈ unitInterval, ∀ s ∈ unitInterval, ‖F r-F s‖ ≤ B*|r-s|)
    (j : Fin L) :
    ‖(Real.sqrt (L.val:ℝ))⁻¹ • F (llnDepthGrid L j.castSucc) -
      Real.sqrt (L.val:ℝ) •
        (∫ r in llnDepthGrid L j.castSucc..llnDepthGrid L j.succ, F r)‖ ≤
      (L.val:ℝ)⁻¹*B := by
  let a := llnDepthGrid L j.castSucc
  let b := llnDepthGrid L j.succ
  let c := Real.sqrt (L.val:ℝ)
  let δ := (L.val:ℝ)⁻¹
  have ha : a ∈ unitInterval := llnDepthGrid_mem_unitInterval L j.castSucc
  have hb : b ∈ unitInterval := llnDepthGrid_mem_unitInterval L j.succ
  have hab : a ≤ b := llnDepthGrid_castSucc_le_succ L j
  have hwidth : b-a = δ := llnDepthGrid_succ_sub_castSucc L j
  have hcell : Icc a b ⊆ unitInterval := fun _ h => ⟨ha.1.trans h.1,h.2.trans hb.2⟩
  have hF : LipschitzOnWith ⟨B,hB⟩ F unitInterval := by
    apply LipschitzOnWith.of_dist_le_mul
    intro r hr s hs
    simpa only [dist_eq_norm,Real.norm_eq_abs] using hLip r hr s hs
  have hInt : IntervalIntegrable F volume a b := ContinuousOn.intervalIntegrable_of_Icc hab (hF.continuousOn.mono hcell)
  have hRaw := norm_depthIntegral_sub_left_le F hab hB hInt
    (fun r hr => by simpa only [abs_of_nonneg (sub_nonneg.mpr hr.1)] using hLip r (hcell hr) a ha)
  rw [hwidth,norm_sub_rev] at hRaw
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hcδ : c*δ = c⁻¹ := sqrtWidth_mul_inv_width L
  have hcinv : c⁻¹ ≤ 1 := by
    have hL : 1 ≤ (L.val:ℝ) := by exact_mod_cast L.pos
    apply (inv_le_one₀ (Real.sqrt_pos.2 (Nat.cast_pos.mpr L.pos))).2
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hL
  change ‖c⁻¹ • F a - c • (∫ r in a..b, F r)‖ ≤ δ*B
  rw [← hcδ,← smul_smul,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
  calc
    _ ≤ c*(B*δ^2) := mul_le_mul_of_nonneg_left hRaw hc
    _ = (c*δ)*(δ*B) := by ring
    _ ≤ δ*B := by rw [hcδ]; exact mul_le_of_le_one_left (mul_nonneg hδ hB) hcinv

end CompositionalNetwork
