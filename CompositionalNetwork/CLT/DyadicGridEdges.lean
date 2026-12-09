import CompositionalNetwork.CLT.DyadicGridChaining

/-! Compact finite enumeration of square-grid edges, with no quadratic
all-pairs loss in the probability union bound. -/
namespace CompositionalNetwork

/-- Index horizontal and vertical adjacent edges of the level-n square. -/
abbrev samplingGridEdge (n : ℕ) :=
  Bool × Fin ((2:ℕ)^n) × Fin ((2:ℕ)^n+1)

/-- The two adjacent endpoints, choosing the direction by one Boolean. -/
noncomputable def samplingGridEdgeEnds (n : ℕ) (e : samplingGridEdge n) :
    SamplingSquare × SamplingSquare :=
  if e.1 then
    (samplingGridPoint n (e.2.1.castSucc,e.2.2), samplingGridPoint n (e.2.1.succ,e.2.2))
  else
    (samplingGridPoint n (e.2.2,e.2.1.castSucc), samplingGridPoint n (e.2.2,e.2.1.succ))

theorem card_samplingGridEdge (n : ℕ) :
    Fintype.card (samplingGridEdge n) = 2*(2:ℕ)^n*((2:ℕ)^n+1) := by
  simp [samplingGridEdge, Nat.mul_assoc]

theorem dist_dyadicGridPoint_castSucc_succ (n : ℕ) (k : Fin ((2:ℕ)^n)) :
    dist (dyadicGridPoint n k.castSucc) (dyadicGridPoint n k.succ) = ((2:ℝ)^n)⁻¹ := by
  have hN : 0 < (2:ℝ)^n := by positivity
  change |((k.castSucc.val:ℕ):ℝ)/(2:ℝ)^n-((k.succ.val:ℕ):ℝ)/(2:ℝ)^n| = _
  rw [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, ← sub_div, abs_div,
    abs_of_pos hN, show (k.val:ℝ)-(k.val+1) = -1 by ring, abs_neg, abs_one, one_div]

theorem dist_samplingGridEdgeEnds (n : ℕ) (e : samplingGridEdge n) :
    dist (samplingGridEdgeEnds n e).1 (samplingGridEdgeEnds n e).2 = ((2:ℝ)^n)⁻¹ := by
  have hpos : 0 ≤ ((2:ℝ)^n)⁻¹ := by positivity
  rcases e with ⟨b,i,j⟩
  cases b <;>
    simp [samplingGridEdgeEnds, samplingGridPoint, Prod.dist_eq,
      dist_dyadicGridPoint_castSucc_succ, hpos]

private theorem dyadicGridIndex_close (n : ℕ) (i j : Fin ((2:ℕ)^n+1))
    (h : dist (dyadicGridPoint n i) (dyadicGridPoint n j) ≤ ((2:ℝ)^n)⁻¹) :
    i.val ≤ j.val+1 ∧ j.val ≤ i.val+1 := by
  have hN : 0 < (2:ℝ)^n := by positivity
  change |(i.val:ℝ)/(2:ℝ)^n-(j.val:ℝ)/(2:ℝ)^n| ≤ _ at h
  rw [← sub_div,abs_div,abs_of_pos hN, ← one_div, div_le_div_iff_of_pos_right hN,
    abs_sub_le_iff] at h
  constructor
  · exact_mod_cast (show (i.val:ℝ) ≤ (j.val:ℝ)+1 by linarith only [h.1])
  · exact_mod_cast (show (j.val:ℝ) ≤ (i.val:ℝ)+1 by linarith only [h.2])

/-- Distances for any neighboring pair cost at most two enumerated edges.
No path continuity is needed for this finite comparison. -/
theorem dist_le_of_samplingGrid_adjacent_edges
    {H : Type*} [PseudoMetricSpace H] (f : SamplingSquare → H)
    (n : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (he : ∀ e : samplingGridEdge n,
      dist (f (samplingGridEdgeEnds n e).1) (f (samplingGridEdgeEnds n e).2) ≤ b)
    (i j : samplingGrid n)
    (hij : dist (samplingGridPoint n i) (samplingGridPoint n j) ≤ ((2:ℝ)^n)⁻¹) :
    dist (f (samplingGridPoint n i)) (f (samplingGridPoint n j)) ≤ 2*b := by
  have hx (u v w : Fin ((2:ℕ)^n+1)) (h₁ : u.val ≤ v.val+1) (h₂ : v.val ≤ u.val+1) :
      dist (f (samplingGridPoint n (u,w))) (f (samplingGridPoint n (v,w))) ≤ b := by
    rcases lt_trichotomy u.val v.val with h|h|h
    · let k : Fin ((2:ℕ)^n) := ⟨u.val, by omega⟩
      have e₁ : k.castSucc = u := Fin.ext rfl
      have e₂ : k.succ = v := Fin.ext (by change u.val+1 = v.val; omega)
      simpa only [samplingGridEdgeEnds, if_pos (by decide : (true : Bool) = true), e₁, e₂]
        using he (true,k,w)
    · rw [Fin.ext h, dist_self]
      exact hb
    · let k : Fin ((2:ℕ)^n) := ⟨v.val, by omega⟩
      have e₁ : k.castSucc = v := Fin.ext rfl
      have e₂ : k.succ = u := Fin.ext (by change v.val+1 = u.val; omega)
      rw [dist_comm]
      simpa only [samplingGridEdgeEnds, if_pos (by decide : (true : Bool) = true), e₁, e₂]
        using he (true,k,w)
  have hy (u v w : Fin ((2:ℕ)^n+1)) (h₁ : u.val ≤ v.val+1) (h₂ : v.val ≤ u.val+1) :
      dist (f (samplingGridPoint n (w,u))) (f (samplingGridPoint n (w,v))) ≤ b := by
    rcases lt_trichotomy u.val v.val with h|h|h
    · let k : Fin ((2:ℕ)^n) := ⟨u.val, by omega⟩
      have e₁ : k.castSucc = u := Fin.ext rfl
      have e₂ : k.succ = v := Fin.ext (by change u.val+1 = v.val; omega)
      simpa only [samplingGridEdgeEnds, if_neg (by decide : (false : Bool) ≠ true), e₁, e₂]
        using he (false,k,w)
    · rw [Fin.ext h, dist_self]
      exact hb
    · let k : Fin ((2:ℕ)^n) := ⟨v.val, by omega⟩
      have e₁ : k.castSucc = v := Fin.ext rfl
      have e₂ : k.succ = u := Fin.ext (by change v.val+1 = u.val; omega)
      rw [dist_comm]
      simpa only [samplingGridEdgeEnds, if_neg (by decide : (false : Bool) ≠ true), e₁, e₂]
        using he (false,k,w)
  rw [Prod.dist_eq,max_le_iff] at hij
  obtain ⟨hxi,hxj⟩ := dyadicGridIndex_close n i.1 j.1 hij.1
  obtain ⟨hyi,hyj⟩ := dyadicGridIndex_close n i.2 j.2 hij.2
  calc
    _ ≤ dist (f (samplingGridPoint n (i.1,i.2))) (f (samplingGridPoint n (j.1,i.2))) +
        dist (f (samplingGridPoint n (j.1,i.2))) (f (samplingGridPoint n (j.1,j.2))) :=
      dist_triangle _ _ _
    _ ≤ _ := by linarith only [hx i.1 j.1 i.2 hxi hxj, hy i.2 j.2 j.1 hyi hyj]

end CompositionalNetwork
