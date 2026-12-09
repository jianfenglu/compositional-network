import CompositionalNetwork.CLT.ClippedMesh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Quantitative clipped Riemann comparison in a Banach output norm. -/
namespace CompositionalNetwork
open MeasureTheory Set Finset
open scoped Interval NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The deterministic Riemann part of (173)–(175) in an arbitrary Banach
norm. Only the unit depth interval is used. Taking a finite L¹ family of
orthonormal tests gives the dimension-free trace estimate. -/
theorem norm_weighted_covariance_sum_sub_integral_le
    (L : ℕ+) (F : ℝ → E) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ x ∈ Icc (0 : ℝ) 1, ‖F x‖ ≤ M) {D : ℝ≥0}
    (hLip : LipschitzOnWith D F (Icc (0 : ℝ) 1))
    {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    ‖(L.val : ℝ)⁻¹ • (∑ i : Fin L,
        (forcingWeight L i s * forcingWeight L i r) • F (llnDepthGrid L i.castSucc)) -
      ∫ u in (0 : ℝ)..min s r, F u‖ ≤ (L.val : ℝ)⁻¹ * (M + D) := by
  let q := min s r
  have hq : q ∈ Icc (0 : ℝ) 1 := ⟨le_min hs.1 hr.1, (min_le_left _ _).trans hs.2⟩
  let h : ℝ := (L.val : ℝ)⁻¹
  have hh : 0 ≤ h := inv_nonneg.mpr (Nat.cast_nonneg _)
  let c (j : ℕ) := min q ((j : ℝ) / (L.val : ℝ))
  have hc (j : ℕ) : c j ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min hq.1 (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), (min_le_left _ _).trans hq.2⟩
  have hc₀ : c 0 = 0 := by simp [c, min_eq_right hq.1]
  have hcN : c L.val = q := by
    have hL : (L.val : ℝ) ≠ 0 := (Nat.cast_pos.mpr L.pos).ne'
    simp [c, hL, min_eq_left hq.2]
  have hcMono : Monotone c := fun _ _ hj =>
    min_le_min_left _ (div_le_div_of_nonneg_right (by exact_mod_cast hj) (Nat.cast_nonneg _))
  have hInt (i : ℕ) : IntervalIntegrable F volume (c i) (c (i + 1)) := by
    apply ContinuousOn.intervalIntegrable_of_Icc (hcMono (Nat.le_succ i))
    exact hLip.continuousOn.mono (Icc_subset_Icc (hc i).1 (hc (i + 1)).2)
  have hTelescope (G : ℝ → ℝ) (hGi : ∀ i : ℕ, IntervalIntegrable G volume (c i) (c (i + 1))) :
      (∑ i : Fin L, ∫ u in (c i.val)..c (i.val + 1), G u) = ∫ u in 0..q, G u := by
    rw [Fin.sum_univ_eq_sum_range (fun i => ∫ u in (c i)..c (i + 1), G u)]
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun i _ => hGi i), hc₀, hcN]
  have hSumInt :
      (∑ i : Fin L, ∫ u in (c i.val)..c (i.val + 1), F u) = ∫ u in 0..q, F u := by
    rw [Fin.sum_univ_eq_sum_range (fun i => ∫ u in (c i)..c (i + 1), F u)]
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun i _ => hInt i), hc₀, hcN]
  have hLen : (∑ i : Fin L, (c (i.val + 1) - c i.val)) = q := by
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] using
      hTelescope (fun _ => 1) (fun _ => intervalIntegrable_const)
  have hCell (i : Fin L) :
      h * forcingWeight L i q = c (i.val + 1) - c i.val :=
    forcingWeight_mul_mesh_eq_clipped_length L i q
  let B (i : Fin L) := F (llnDepthGrid L i.castSucc)
  have hLocal (i : Fin L) :
      ‖(c (i.val + 1) - c i.val) • B i - ∫ u in (c i.val)..c (i.val + 1), F u‖ ≤
        ((D : ℝ) * h) * (c (i.val + 1) - c i.val) := by
    by_cases hlow : q ≤ llnDepthGrid L i.castSucc
    · have h0 : c i.val = q := min_eq_left hlow
      have h1 : c (i.val + 1) = q := min_eq_left (hlow.trans (llnDepthGrid_castSucc_le_succ L i))
      simp [h0, h1]
    · have h0 : c i.val = llnDepthGrid L i.castSucc := min_eq_right (le_of_not_ge hlow)
      have hs' : c i.val ≤ c (i.val + 1) := hcMono (Nat.le_succ _)
      rw [← intervalIntegral.integral_const, ← intervalIntegral.integral_sub intervalIntegrable_const (hInt i)]
      have hBound (x : ℝ) (hx : x ∈ uIoc (c i.val) (c (i.val + 1))) :
          ‖B i - F x‖ ≤ (D : ℝ) * h := by
        rw [uIoc_of_le hs'] at hx
        have hxunit : x ∈ Icc (0 : ℝ) 1 := ⟨(hc i.val).1.trans hx.1.le, hx.2.trans (hc _).2⟩
        have hxright : x ≤ llnDepthGrid L i.succ := hx.2.trans (min_le_right _ _)
        have hxleft : llnDepthGrid L i.castSucc ≤ x := h0 ▸ hx.1.le
        have hm : dist (llnDepthGrid L i.castSucc) x ≤ h := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxleft)]
          have hmesh : llnDepthGrid L i.succ - llnDepthGrid L i.castSucc = h :=
            llnDepthGrid_succ_sub_castSucc L i
          linarith only [hxright, hmesh]
        have H := (hLip.dist_le_mul _ (llnDepthGrid_mem_unitInterval L i.castSucc) _ hxunit).trans
          (mul_le_mul_of_nonneg_left hm D.coe_nonneg)
        simpa only [B, dist_eq_norm] using H
      simpa only [abs_of_nonneg (sub_nonneg.mpr hs')] using
        intervalIntegral.norm_integral_le_of_norm_le_const hBound
  let W (i : Fin L) := forcingWeight L i s * forcingWeight L i r
  let w (i : Fin L) := forcingWeight L i q
  have hCap : ‖h • (∑ i, W i • B i) - h • (∑ i, w i • B i)‖ ≤ h * M := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
    apply mul_le_mul_of_nonneg_left _ hh
    rw [← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    simp_rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ ∑ i, |W i - w i| * M := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hB _ (llnDepthGrid_mem_unitInterval L i.castSucc)) (abs_nonneg _)
      _ = (∑ i, |W i - w i|) * M := (Finset.sum_mul ..).symm
      _ ≤ M := (mul_le_mul_of_nonneg_right (sum_abs_forcingWeight_product_sub_le_one L s r) hM).trans_eq (one_mul _)
  have hQuad : ‖h • (∑ i, w i • B i) - ∫ u in (0 : ℝ)..q, F u‖ ≤ (D : ℝ) * h := by
    rw [← hSumInt, Finset.smul_sum, ← Finset.sum_sub_distrib]
    simp only [← mul_smul, w, hCell]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ i : Fin L, ((D : ℝ) * h) * (c (i.val+1) - c i.val) :=
        Finset.sum_le_sum fun i _ => hLocal i
      _ = ((D : ℝ) * h) * q := by rw [← Finset.mul_sum, hLen]
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg D.coe_nonneg hh) hq.2
  change ‖h • (∑ i, W i • B i) - ∫ u in (0 : ℝ)..q, F u‖ ≤ h * (M + D)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (h • ∑ i, w i • B i) _).trans
  exact (add_le_add hCap hQuad).trans_eq (by ring)

end CompositionalNetwork
