import CompositionalNetwork.CLT.FluctuationAccumulatedGronwall

/-! The outgoing-to-incoming deterministic bound. -/
namespace CompositionalNetwork

variable {E : Type*} [NormedAddCommGroup E]

/-- The outgoing-to-incoming recurrence inherits the same stability after
applying the exact finite index reversal. -/
theorem gridFluctuation_bound_of_accumulated_backward
    (L : ℕ+) (u w : Fin (L.val+1) → E) {K B W : ℝ}
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hW : 0 ≤ W) (hw : ∀ i, ‖w i‖ ≤ W)
    (hStep : ∀ j : Fin L,
      ‖(u j.castSucc-w j.castSucc)-(u j.succ-w j.succ)‖ ≤
        (L.val:ℝ)⁻¹*(K*‖u j.succ‖+B)) :
    ∀ i, ‖u i‖ ≤ W+Real.exp (K+1)*(‖u (Fin.last L)-w (Fin.last L)‖+K*W+B) := by
  let u' (i : Fin (L.val+1)) := u i.rev
  let w' (i : Fin (L.val+1)) := w i.rev
  have hh := gridFluctuation_bound_of_accumulated_forward L u' w' hK hB hW
    (fun j => hw j.rev) (fun j => by simpa [u',w',Fin.rev_succ,Fin.rev_castSucc] using hStep j.rev)
  intro i
  simpa [u',w',Fin.rev_rev,Fin.rev_zero] using hh i.rev

end CompositionalNetwork
