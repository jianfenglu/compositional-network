import CompositionalNetwork.CLT.NativeTrainingGridTelescoping
import CompositionalNetwork.CLT.FiniteGridComparison
import CompositionalNetwork.CLT.FiniteForcing

/-! Literal continuous-depth affine interpolation for Lemma 4.4, via the
same affine hinge weights as the actual paper's initialization forcing. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def nativeTrainingDepthAffine
    (L : ℕ+) (u : Fin (L.val+1) → E) (s : Depth) : E :=
  u 0+∑ j : Fin L, forcingWeight L j s • (u j.succ-u j.castSucc)

theorem nativeTrainingDepthAffine_continuous
    {A : Type*} [TopologicalSpace A] (L : ℕ+) (u : A → Fin (L.val+1) → E)
    (hu : ∀ j, Continuous (fun t => u t j)) :
    Continuous (fun q : A × Depth => nativeTrainingDepthAffine L (u q.1) q.2) := by
  unfold nativeTrainingDepthAffine
  refine ((hu 0).comp continuous_fst).add (continuous_finset_sum Finset.univ fun j _ => ?_)
  exact ((continuous_forcingWeight L j).comp (continuous_subtype_val.comp continuous_snd)).smul
    (((hu j.succ).sub (hu j.castSucc)).comp continuous_fst)

private theorem nativeGridDepth_mono_on_fin (L : ℕ+) :
    Monotone (llnDepthGrid L) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg _)

theorem nativeTrainingDepthAffine_cell
    (L : ℕ+) (u : Fin (L.val+1) → E) (s : Depth) (j : Fin L)
    (hs₀ : llnDepthGrid L j.castSucc ≤ (s:ℝ)) (hs₁ : (s:ℝ) ≤ llnDepthGrid L j.succ) :
    let lam := (L.val:ℝ)*((s:ℝ)-llnDepthGrid L j.castSucc)
    nativeTrainingDepthAffine L u s = (1-lam) • u j.castSucc+lam • u j.succ := by
  classical
  let lam := (L.val:ℝ)*((s:ℝ)-llnDepthGrid L j.castSucc)
  let Δ (i : Fin L) := u i.succ-u i.castSucc
  let P := (Finset.univ : Finset (Fin L)).filter (fun i => i.val < j.val)
  have hj : j ∉ P := by simp [P]
  have hs : (∑ i : Fin L, forcingWeight L i s • Δ i) =
      (∑ i ∈ P, Δ i)+lam • Δ j := by
    have hk (i : Fin L) : forcingWeight L i s • Δ i =
        (if i.val < j.val then Δ i else if i=j then lam • Δ j else 0) := by
      split_ifs with h hEq
      · have hi : i.succ ≤ j.castSucc := by
          change i.val+1 ≤ j.val
          omega
        rw [forcingWeight_eq_one_of_right_le _ _ ((nativeGridDepth_mono_on_fin L hi).trans hs₀),one_smul]
      · subst i
        rw [forcingWeight_eq_cell _ _ hs₀ hs₁]
      · have hi : j.succ ≤ i.castSucc := by
          change j.val+1 ≤ i.val
          have hne : i.val ≠ j.val := fun he => hEq (Fin.ext he)
          omega
        rw [forcingWeight_eq_zero_of_le _ _ (hs₁.trans (nativeGridDepth_mono_on_fin L hi)),zero_smul]
    have he (i : Fin L) :
        (if i.val < j.val then Δ i else if i=j then lam • Δ j else 0) =
          (if i.val < j.val then Δ i else 0)+(if i=j then lam • Δ j else 0) := by
      by_cases h : i=j
      · subst i; simp
      · simp [h]
    simp_rw [hk,he]
    rw [Finset.sum_add_distrib,← Finset.sum_filter]
    simp [P]
  have ht := nativeTraining_prefix_sum L u Δ (u 0) rfl (fun _ => rfl) j.castSucc
  change u j.castSucc=u 0+∑ i ∈ P, Δ i at ht
  change u 0+(∑ i : Fin L, forcingWeight L i s • Δ i) = _
  rw [hs,← add_assoc,← ht]
  change u j.castSucc+lam • (u j.succ-u j.castSucc)=_
  rw [smul_sub,sub_smul,one_smul]
  abel

theorem nativeTrainingDepth_hasCell (L : ℕ+) (s : Depth) :
    ∃ j : Fin L, llnDepthGrid L j.castSucc ≤ (s:ℝ) ∧ (s:ℝ) ≤ llnDepthGrid L j.succ := by
  classical
  let P := (Finset.univ : Finset (Fin L)).filter (fun j => llnDepthGrid L j.castSucc ≤ (s:ℝ))
  have hP : P.Nonempty := by
    let j : Fin L := ⟨0,L.pos⟩
    refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    change llnDepthGrid L 0 ≤ _
    rw [llnDepthGrid_zero]
    exact s.property.1
  let j := P.max' hP
  have hj := (Finset.mem_filter.mp (P.max'_mem hP)).2
  refine ⟨j,hj,?_⟩
  by_contra! hn
  have hj1 : j.val+1 < L.val := by
    by_contra! hh
    have hA : j.succ = Fin.last L.val := by
      apply Fin.ext
      change j.val+1=L.val
      exact Nat.le_antisymm (Nat.succ_le_of_lt j.isLt) hh
    rw [hA] at hn
    have hL : llnDepthGrid L (Fin.last L.val) = 1 := by
      change (L.val:ℝ)/(L.val:ℝ)=1
      exact div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt L.pos))
    rw [hL] at hn
    exact (not_lt_of_ge s.property.2) hn
  let i : Fin L := ⟨j.val+1,hj1⟩
  have hi : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn.le⟩
  have hi' : i ≤ j := P.le_max' i hi
  change j.val+1 ≤ j.val at hi'
  omega

theorem nativeTrainingDepthAffine_error_le
    (L : ℕ+) (u : Fin (L.val+1) → E) (w : Depth → E) {D η : ℝ}
    (hU : ∀ i, ‖u i-w (nativeLayerGridDepth L i)‖ ≤ D)
    (hW : ∀ r s : Depth, |(s:ℝ)-(r:ℝ)| ≤ (L.val:ℝ)⁻¹ → ‖w s-w r‖ ≤ η) (s : Depth) :
    ‖nativeTrainingDepthAffine L u s-w s‖ ≤ D+η := by
  obtain ⟨j,h₀,h₁⟩ := nativeTrainingDepth_hasCell L s
  let r₀ := nativeLayerGridDepth L j.castSucc
  let r₁ := nativeLayerGridDepth L j.succ
  change (r₀:ℝ) ≤ (s:ℝ) at h₀
  change (s:ℝ) ≤ (r₁:ℝ) at h₁
  let lam := (L.val:ℝ)*((s:ℝ)-(r₀:ℝ))
  have hL : 0 < (L.val:ℝ) := Nat.cast_pos.mpr L.pos
  have hl₀ : 0 ≤ lam := mul_nonneg hL.le (sub_nonneg.mpr h₀)
  have hwidth : (r₁:ℝ)-(r₀:ℝ) = (L.val:ℝ)⁻¹ := llnDepthGrid_succ_sub_castSucc L j
  have hl₁ : lam ≤ 1 := by
    dsimp [lam]
    apply (mul_le_mul_of_nonneg_left (sub_le_sub_right h₁ (r₀:ℝ)) hL.le).trans
    rw [hwidth,mul_inv_cancel₀ hL.ne']
  have hb₀ : |(r₀:ℝ)-(s:ℝ)| ≤ (L.val:ℝ)⁻¹ := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h₀),← hwidth]
    exact sub_le_sub_right h₁ _
  have hb₁ : |(r₁:ℝ)-(s:ℝ)| ≤ (L.val:ℝ)⁻¹ := by
    rw [abs_of_nonneg (sub_nonneg.mpr h₁),← hwidth]
    exact sub_le_sub_left h₀ _
  rw [nativeTrainingDepthAffine_cell L u s j h₀ h₁]
  exact affineInterpolation_error_le (u j.castSucc) (u j.succ) (w r₀) (w r₁) (w s)
    hl₀ hl₁ (hU j.castSucc) (hU j.succ) (hW s r₀ hb₀) (hW s r₁ hb₁)

end CompositionalNetwork.CLT

