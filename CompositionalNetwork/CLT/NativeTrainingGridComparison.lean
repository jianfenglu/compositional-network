import CompositionalNetwork.CLT.NativeParameterErrorRMS
import CompositionalNetwork.CLT.NativeLayerIndexBridge

/-! Native C.12 uniform finite-grid response error closure. All hypotheses
are identities of actual error rows or separately paid raw remainder
vectors: no unknown compared inequality is assumed. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory
open scoped BigOperators Interval

variable {E F P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

/-- Width-index coercion into the checked integer-grid Grönwall theorem. -/
noncomputable def nativeGridErrorNorm {V : Type*} [NormedAddCommGroup V]
    (L : ℕ+) (g : ℝ → Fin (L.val+1) → V) (k : ℕ) (t : ℝ) : ℝ :=
  if h : k ≤ L.val then ‖g t ⟨k,Nat.lt_succ_of_le h⟩‖ else 0

@[simp] theorem nativeGridErrorNorm_at {V : Type*} [NormedAddCommGroup V]
    (L : ℕ+) (g : ℝ → Fin (L.val+1) → V) (k : Fin (L.val+1)) (t : ℝ) :
    nativeGridErrorNorm L g k.val t = ‖g t k‖ := by
  unfold nativeGridErrorNorm
  rw [dif_pos (Nat.le_of_lt_succ k.isLt)]

theorem nativeGridErrorNorm_continuous {V : Type*} [NormedAddCommGroup V]
    (L : ℕ+) (g : ℝ → Fin (L.val+1) → V)
    (hg : ∀ k, Continuous (fun t => g t k)) (k : ℕ) :
    Continuous (nativeGridErrorNorm L g k) := by
  by_cases h : k ≤ L.val
  · let i : Fin (L.val+1) := ⟨k,Nat.lt_succ_of_le h⟩
    have he : nativeGridErrorNorm L g k = (fun t => ‖g t i‖) := by
      funext t
      exact nativeGridErrorNorm_at L g i t
    exact he.symm ▸ (hg i).norm
  · have he : nativeGridErrorNorm L g k = (fun _ => (0 : ℝ)) := by
      funext t; exact dif_neg h
    exact he.symm ▸ continuous_const

theorem nativeGridErrorNorm_nonneg {V : Type*} [NormedAddCommGroup V]
    (L : ℕ+) (g : ℝ → Fin (L.val+1) → V) (k : ℕ) (t : ℝ) :
    0 ≤ nativeGridErrorNorm L g k t := by
  by_cases h : k ≤ L.val <;> simp [nativeGridErrorNorm,h]

/-- The uniform native C.12 receiver with their exact width, maps, and
outgoing right tags. Applies once the five weighted and independent
nonlinear/grid errors have been assembled into the two R rows and one
genuine empirical-RMS parameter remainder. -/
theorem nativeFiniteTrainingGrid_errorComparison
    (L : ℕ+) {T C ε : ℝ} (hT : 0 ≤ T) (hC : 1 ≤ C) (hε : 0 ≤ ε)
    (g : ℝ → Fin (L.val+1) → E) (h : ℝ → Fin (L.val+1) → F)
    (q v r : ℝ → PiLp 2 (fun _ : Fin L => P))
    (JA : ℝ → Fin L → E →L[ℝ] E) (KA : ℝ → Fin L → P →L[ℝ] E)
    (JH : ℝ → Fin L → F →L[ℝ] F) (BH : ℝ → Fin L → E →L[ℝ] F)
    (DH : ℝ → Fin L → P →L[ℝ] F) (term : E →L[ℝ] F)
    (RG : ℝ → Fin (L.val+1) → E) (RH : ℝ → Fin (L.val+1) → F)
    (hg : ∀ j, Continuous (fun t => g t j)) (hh : ∀ j, Continuous (fun t => h t j))
    (hq : Continuous q) (hv : Continuous v)
    (hA : ∀ t ∈ Icc 0 T, ∀ j, ‖JA t j‖ ≤ C ∧ ‖KA t j‖ ≤ C ∧
      ‖JH t j‖ ≤ C ∧ ‖BH t j‖ ≤ C ∧ ‖DH t j‖ ≤ C)
    (hTerm : ∀ z, ‖term z‖ ≤ ‖z‖)
    (hR : ∀ t ∈ Icc 0 T, (∀ j, ‖RG t j‖ ≤ ε ∧ ‖RH t j‖ ≤ ε) ∧ layerRMS L (r t) ≤ ε)
    (hGEq : ∀ (t : ℝ), t ∈ Icc 0 T → ∀ k : Fin (L.val+1),
      g t k =
        (∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => j.val < k.val),
          (L.val : ℝ)⁻¹ • JA t j (g t j.castSucc)) +
        (∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => j.val < k.val),
          (L.val : ℝ)⁻¹ • KA t j (q t j)) + RG t k)
    (hHEq : ∀ (t : ℝ), t ∈ Icc 0 T → ∀ k : Fin (L.val+1),
      h t k = term (g t (Fin.last L.val)) +
        (∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => k.val ≤ j.val),
          (L.val : ℝ)⁻¹ • JH t j (h t j.succ)) +
        (∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => k.val ≤ j.val),
          (L.val : ℝ)⁻¹ • BH t j (g t j.castSucc)) +
        (∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => k.val ≤ j.val),
          (L.val : ℝ)⁻¹ • DH t j (q t j)) + RH t k)
    (hQEq : ∀ t ∈ Icc 0 T, ∀ j : Fin L, q t j = ∫ u in 0..t, v u j)
    (hQrow : ∀ t ∈ Icc 0 T, ∀ j : Fin L, ‖v t j‖ ≤ C*‖q t j‖ +
      C*(gridMaximum L.val (nativeGridErrorNorm L g) t +
        gridMaximum L.val (nativeGridErrorNorm L h) t) + ‖r t j‖) :
    let A := Real.exp C*(C+1)
    let B := Real.exp C*(1+C)*(A+1)
    ∀ t ∈ Icc 0 T, layerRMS L (q t) +
      gridMaximum L.val (nativeGridErrorNorm L g) t +
      gridMaximum L.val (nativeGridErrorNorm L h) t ≤
      ((1+A+B)*Real.exp (C*(1+A+B)*T))*ε := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  let G := nativeGridErrorNorm L g
  let H := nativeGridErrorNorm L h
  have hGc : ∀ k ≤ L.val, Continuous (G k) :=
    fun k _ => nativeGridErrorNorm_continuous L g hg k
  have hHc : ∀ k ≤ L.val, Continuous (H k) :=
    fun k _ => nativeGridErrorNorm_continuous L h hh k
  have hG₀ : ∀ t ∈ Icc 0 T, ∀ k ≤ L.val, 0 ≤ G k t :=
    fun t _ k _ => nativeGridErrorNorm_nonneg L g k t
  have hH₀ : ∀ t ∈ Icc 0 T, ∀ k ≤ L.val, 0 ≤ H k t :=
    fun t _ k _ => nativeGridErrorNorm_nonneg L h k t
  have hEg (f : ℕ → ℝ) (t : ℝ) (hf : ∀ k ≤ L.val, 0 ≤ f k) :
      0 ≤ gridMaximum L.val (fun k _ => f k) t := by
    unfold gridMaximum
    apply (hf 0 (Nat.zero_le _)).trans
    exact Finset.le_sup' (f := f) (Finset.mem_range.mpr (Nat.zero_lt_succ _))
  have hgMax (t : ℝ) (_ : t ∈ Icc 0 T) : 0 ≤ gridMaximum L.val G t :=
    hEg (fun k => G k t) t (fun k _ => nativeGridErrorNorm_nonneg L g k t)
  have hhMax (t : ℝ) (_ : t ∈ Icc 0 T) : 0 ≤ gridMaximum L.val H t :=
    hEg (fun k => H k t) t (fun k _ => nativeGridErrorNorm_nonneg L h k t)
  have hQc : Continuous (fun t => layerRMS L (q t)) := continuous_const.mul hq.norm
  apply finiteGridComparison_uniform L.pos hT hC0 hε G H (fun t => layerRMS L (q t))
    hGc hHc hQc hG₀ hH₀ (fun _ _ => by unfold layerRMS; positivity) ?_ ?_ ?_
  · intro t ht k hk
    let i : Fin (L.val+1) := ⟨k,Nat.lt_succ_of_le hk⟩
    have d := nativeForwardError_prefixBound L i (JA t) (KA t) (g t) (q t)
      (RG t i) C ε hC0 (fun j => (hA t ht j).1) (fun j => (hA t ht j).2.1)
      ((hR t ht).1 i).1 (hGEq t ht i)
    have he : (∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => j.val < k), ‖g t j.castSucc‖) =
        ∑ j ∈ Finset.range k, G j t := by
      calc
        _ = ∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => j.val < k), G j.val t := by
          apply Finset.sum_congr rfl
          intro j _
          exact (nativeGridErrorNorm_at L g j.castSucc t).symm
        _ = _ := native_sum_fin_prefix_eq_natRange L.val k hk (fun j => G j t)
    simpa only [G, i, nativeGridErrorNorm, dif_pos hk, he] using d
  · intro t ht k hk
    let i : Fin (L.val+1) := ⟨k,Nat.lt_succ_of_le hk⟩
    have d := nativeAdjointError_suffixBound L i (JH t) (BH t) (DH t) term
      (g t) (h t) (q t) (RH t i) C ε hC0
      (fun j => (hA t ht j).2.2.1) (fun j => (hA t ht j).2.2.2.1)
      (fun j => (hA t ht j).2.2.2.2) hTerm ((hR t ht).1 i).2 (hHEq t ht i)
    have he (f : ℝ → Fin (L.val+1) → E) :
        (∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => k ≤ j.val), ‖f t j.castSucc‖) =
          ∑ j ∈ Finset.Ico k L.val, nativeGridErrorNorm L f j t := by
      calc
        _ = ∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => k ≤ j.val),
            nativeGridErrorNorm L f j.val t := by
          apply Finset.sum_congr rfl
          intro j _
          exact (nativeGridErrorNorm_at L f j.castSucc t).symm
        _ = _ := native_sum_fin_suffix_eq_natIco L.val k (fun j => nativeGridErrorNorm L f j t)
    have hs :
        (∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => k ≤ j.val), ‖h t j.succ‖) =
          ∑ j ∈ Finset.Ico k L.val, H (j+1) t := by
      calc
        _ = ∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => k ≤ j.val), H (j.val+1) t := by
          apply Finset.sum_congr rfl
          intro j _
          exact (nativeGridErrorNorm_at L h j.succ t).symm
        _ = _ := native_sum_fin_suffix_eq_natIco L.val k (fun j => H (j+1) t)
    have hlast : ‖g t (Fin.last L.val)‖ = G L.val t := (nativeGridErrorNorm_at L g (Fin.last L.val) t).symm
    simpa only [H,i,nativeGridErrorNorm,dif_pos hk,he,hs,hlast] using d
  · exact nativeParameterError_rmsTimeBound L hC hε q v r (gridMaximum L.val G) (gridMaximum L.val H)
      hq hv (continuous_gridMaximum L.val G hGc) (continuous_gridMaximum L.val H hHc)
      hgMax hhMax (fun t ht => (hR t ht).2) hQEq hQrow

end CompositionalNetwork.CLT
