import CompositionalNetwork.CLT.NativeTrainingSumActualRows

/-! From exact native response plus finite sampled rows to finite C.12
error Grönwall inputs. The signed population terms are never dropped. -/
namespace CompositionalNetwork.CLT
open scoped BigOperators

variable {ι G H P : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Norm the post-cancellation forward remainder without making a
sign or independence assumption on any of the input terms. -/
theorem nativeTraining_forwardRemainderBound (c : ℝ) (I : Finset ι)
    (A : ι → G →L[ℝ] G) (C : ι → P →L[ℝ] G) (g : ι → G) (q : ι → P)
    (a b : ι → G) (RA RC localR : G) (B W U : ℝ)
    (hA : ‖∑ j ∈ I, c • (A j (g j)-a j)‖ ≤ W)
    (hC : ‖∑ j ∈ I, c • (C j (q j)-b j)‖ ≤ W)
    (hRA : ‖RA‖ ≤ B) (hRC : ‖RC‖ ≤ B) (hLoc : ‖localR‖ ≤ U) :
    ‖(∑ j ∈ I, c • (A j (g j)-a j))+(∑ j ∈ I, c • (C j (q j)-b j))+RA+RC+localR‖ ≤
      2*W+2*B+U := by
  refine (norm_add_le _ _).trans (add_le_add ?_ hLoc)
  calc
    _ ≤ ‖(∑ j ∈ I, c • (A j (g j)-a j))+(∑ j ∈ I, c • (C j (q j)-b j))+RA‖+‖RC‖ :=
      norm_add_le _ _
    _ ≤ (W+W+B)+B := add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add hA hC)) hRA)) hRC
    _ = _ := by ring

/-- Norm the post-cancellation adjoint remainder, retaining independent
incoming/outgoing labels in the caller's A versus B and D readouts. -/
theorem nativeTraining_adjointRemainderBound (c : ℝ) (I : Finset ι)
    (A : ι → H →L[ℝ] H) (B : ι → G →L[ℝ] H) (D : ι → P →L[ℝ] H)
    (h : ι → H) (g : ι → G) (q : ι → P) (a b d : ι → H)
    (RA RB RD localR : H) (P0 W U : ℝ)
    (hA : ‖∑ j ∈ I, c • (A j (h j)-a j)‖ ≤ W)
    (hB : ‖∑ j ∈ I, c • (B j (g j)-b j)‖ ≤ W)
    (hD : ‖∑ j ∈ I, c • (D j (q j)-d j)‖ ≤ W)
    (hRA : ‖RA‖ ≤ P0) (hRB : ‖RB‖ ≤ P0) (hRD : ‖RD‖ ≤ P0) (hLoc : ‖localR‖ ≤ U) :
    ‖(∑ j ∈ I, c • (A j (h j)-a j))+(∑ j ∈ I, c • (B j (g j)-b j))+
      (∑ j ∈ I, c • (D j (q j)-d j))+RA+RB+RD+localR‖ ≤ 3*W+3*P0+U := by
  have hAB := (norm_add_le _ _).trans (add_le_add hA hB)
  have hABD := (norm_add_le _ _).trans (add_le_add hAB hD)
  have hR1 := (norm_add_le _ _).trans (add_le_add hABD hRA)
  have hR2 := (norm_add_le _ _).trans (add_le_add hR1 hRB)
  have hR3 := (norm_add_le _ _).trans (add_le_add hR2 hRD)
  refine (norm_add_le _ _).trans ((add_le_add hR3 hLoc).trans_eq ?_)
  ring

end CompositionalNetwork.CLT

