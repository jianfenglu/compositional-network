import CompositionalNetwork.CLT.FiniteForcing

/-! The actual accumulated forcing has the original single fresh row
on each grid increment; no estimated noise term is substituted. -/
namespace CompositionalNetwork
open Finset

theorem forcingWeight_grid (L : ℕ+) (i : Fin L) (j : Fin (L.val+1)) :
    forcingWeight L i (llnDepthGrid L j) = if i.val < j.val then 1 else 0 := by
  have hgrid {a b : Fin (L.val+1)} (h : a.val ≤ b.val) :
      llnDepthGrid L a ≤ llnDepthGrid L b :=
    div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
  by_cases h : i.val < j.val
  · rw [if_pos h]
    exact forcingWeight_eq_one_of_right_le L i (hgrid (show i.succ.val ≤ j.val from Nat.succ_le_of_lt h))
  · rw [if_neg h]
    exact forcingWeight_eq_zero_of_le L i (hgrid (show j.val ≤ i.castSucc.val from Nat.le_of_not_gt h))

theorem forcingWeight_grid_sub (L : ℕ+) (i j : Fin L) :
    forcingWeight L i (llnDepthGrid L j.succ)-forcingWeight L i (llnDepthGrid L j.castSucc) =
      if i=j then 1 else 0 := by
  rw [forcingWeight_grid,forcingWeight_grid,Fin.val_succ,Fin.val_castSucc]
  rcases lt_trichotomy i.val j.val with h|h|h
  · rw [if_pos (by omega),if_pos h,if_neg (by intro h'; cases h'; omega)]
    norm_num
  · have he : i=j := Fin.ext h
    subst j
    simp
  · rw [if_neg (by omega),if_neg (by omega),if_neg (by intro h'; cases h'; omega)]
    norm_num

variable {Ω Θ H 𝒯 : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One-cell increment of (39), with its literal inverse-square-root normalization. -/
theorem finiteSamplingField_grid_sub (L : ℕ+) (Ψ : 𝒯 → Fin L → Θ → H)
    (θ : Fin L → Ω → Θ) (t : 𝒯) (a : Ω) (j : Fin L) :
    finiteSamplingField L Ψ θ t (llnDepthGrid L j.succ) a -
      finiteSamplingField L Ψ θ t (llnDepthGrid L j.castSucc) a =
      (Real.sqrt (L.val:ℝ))⁻¹ • Ψ t j (θ j a) := by
  simp only [finiteSamplingField, ← smul_sub, ← Finset.sum_sub_distrib, ← sub_smul, forcingWeight_grid_sub]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    rw [if_neg hi, zero_smul]
  · simp

end CompositionalNetwork
