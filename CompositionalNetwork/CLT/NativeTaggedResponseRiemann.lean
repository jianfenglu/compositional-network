import CompositionalNetwork.CLT.ResponseRiemannGrid

/-! Exact endpoint arrangement of the five Riemann sums (243). The only
non-left tag is the adjoint matrix multiplying the next-depth H value. -/
namespace CompositionalNetwork.CLT
open MeasureTheory Set
open scoped Interval BigOperators

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem tagged_nativeGrid_depth_mem (L : ℕ) (hL : L ≠ 0) {k : ℕ}
    (hk : k ≤ L) : nativeDepthTagNode L k ∈ Icc (0 : ℝ) 1 := by
  have hd : 0 < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hL
  exact ⟨div_nonneg (Nat.cast_nonneg _) hd.le, (div_le_one hd).2 (Nat.cast_le.mpr hk)⟩

/-- Uniform-grid left-tag Riemann error, without replacing the true physical
tag by a fictitious independent sample. -/
theorem nativeRiemann_left_depthLipschitz
    (L : ℕ) (hL : L ≠ 0) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ L)
    (f : ℝ → E) (hf : Continuous f) (B : ℝ) (hB : 0 ≤ B)
    (hLip : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ‖f r-f s‖ ≤ B*|r-s|) :
    ‖(∑ j ∈ Finset.Ico a b, (L : ℝ)⁻¹ • f (nativeDepthTagNode L j)) -
      (∫ s in nativeDepthTagNode L a..nativeDepthTagNode L b, f s)‖ ≤ B*(L : ℝ)⁻¹ := by
  have hLr : 0 < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hL
  apply norm_nativeGrid_taggedRiemann_le L hL a b hab hb f _
    (B*(L : ℝ)⁻¹) (mul_nonneg hB (inv_nonneg.mpr hLr.le))
    (fun _ _ => hf.intervalIntegrable _ _)
  intro j hj s hs
  have hjb := (Finset.mem_Ico.mp hj).2
  have hjL := hjb.le.trans hb
  have h₀ := tagged_nativeGrid_depth_mem L hL hjL
  have h₁ := tagged_nativeGrid_depth_mem L hL ((Nat.succ_le_of_lt hjb).trans hb)
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨h₀.1.trans hs.1, hs.2.trans h₁.2⟩
  refine (hLip _ h₀ s hs').trans (mul_le_mul_of_nonneg_left ?_ hB)
  rw [abs_of_nonpos (sub_nonpos.mpr hs.1), neg_sub, ← nativeDepthTagNode_step L hL j]
  exact sub_le_sub_right hs.2 _

omit [CompleteSpace E] in
/-- Mixed tag of the manuscript's actual adjoint equation, using A from the
left endpoint, H from the strict suffix. -/
theorem nativeRiemann_mixedAdjoint_depthLipschitz
    (L : ℕ) (hL : L ≠ 0) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ L)
    (A : ℝ → E →L[ℝ] F) (H : ℝ → E) (hA : Continuous A) (hH : Continuous H)
    (BA BH B : ℝ) (hBA : 0 ≤ BA) (hBH : 0 ≤ BH) (hB : 0 ≤ B)
    (hAb : ∀ r ∈ Icc (0 : ℝ) 1, ‖A r‖ ≤ BA)
    (hHL : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ‖H r-H s‖ ≤ BH*|r-s|)
    (hLip : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖A r (H r)-A s (H s)‖ ≤ B*|r-s|) :
    ‖(∑ j ∈ Finset.Ico a b, (L : ℝ)⁻¹ •
      A (nativeDepthTagNode L j) (H (nativeDepthTagNode L (j+1)))) -
        (∫ s in nativeDepthTagNode L a..nativeDepthTagNode L b, A s (H s))‖ ≤
      (BA*BH+B)*(L : ℝ)⁻¹ := by
  have hLr : 0 < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hL
  apply norm_nativeGrid_taggedRiemann_le L hL a b hab hb (fun s => A s (H s)) _
    ((BA*BH+B)*(L : ℝ)⁻¹) (by positivity) (fun _ _ => (hA.clm_apply hH).intervalIntegrable _ _)
  intro j hj s hs
  let l := nativeDepthTagNode L j
  let r := nativeDepthTagNode L (j+1)
  have hjb := (Finset.mem_Ico.mp hj).2
  have hl₀ := tagged_nativeGrid_depth_mem L hL (hjb.le.trans hb)
  have hr₀ := tagged_nativeGrid_depth_mem L hL ((Nat.succ_le_of_lt hjb).trans hb)
  have hs₀ : s ∈ Icc (0 : ℝ) 1 := ⟨hl₀.1.trans hs.1, hs.2.trans hr₀.2⟩
  have hlr : r-l = (L : ℝ)⁻¹ := nativeDepthTagNode_step L hL j
  have hr_l : l ≤ r := nativeDepthTagNode_mono L (Nat.le_succ j)
  have hl_s : l ≤ s := hs.1
  have hs_r : s ≤ r := hs.2
  change ‖A l (H r)-A s (H s)‖ ≤ _
  have he : A l (H r)-A s (H s) = A l (H r-H l)+(A l (H l)-A s (H s)) := by
    rw [map_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have h₁ : ‖A l (H r-H l)‖ ≤ BA*(BH*(L : ℝ)⁻¹) := by
    refine ((A l).le_opNorm _).trans (mul_le_mul (hAb _ hl₀) ?_ (norm_nonneg _) hBA)
    have hloc : ‖H r - H l‖ ≤ BH * |r-l| := hHL r hr₀ l hl₀
    rw [abs_of_nonneg (sub_nonneg.mpr hr_l), hlr] at hloc
    exact hloc
  have h₂ : ‖A l (H l)-A s (H s)‖ ≤ B*(L : ℝ)⁻¹ := by
    refine (hLip _ hl₀ _ hs₀).trans (mul_le_mul_of_nonneg_left ?_ hB)
    rw [abs_of_nonpos (sub_nonpos.mpr hl_s), neg_sub, ← hlr]
    exact sub_le_sub_right hs_r _
  calc
    _ ≤ BA*(BH*(L : ℝ)⁻¹)+B*(L : ℝ)⁻¹ := add_le_add h₁ h₂
    _ = _ := by ring

end CompositionalNetwork.CLT
