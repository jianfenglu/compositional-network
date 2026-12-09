import CompositionalNetwork.CLT.NativeTrainingErrorRowBounds
import CompositionalNetwork.CLT.NativeTrainingErrorRowAlgebra

/-! Input-exact finite C.12 comparison rows. This module separates
cancellation from the estimates, preserving each of the five native
centered rows and each signed quadrature remainder. -/
namespace CompositionalNetwork.CLT
open scoped BigOperators

variable {ι G H P : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem nativeTraining_forwardComparisonRow
    (I : Finset ι) (c : ℝ) (A : ι → G →L[ℝ] G) (C : ι → P →L[ℝ] G)
    (g ghat : ι → G) (q qhat : ι → P) (a b : ι → G)
    (G₀ Ghat w RA RC loc : G) (W B U : ℝ)
    (he : G₀ = w+(∑ j ∈ I, c • A j (g j))+(∑ j ∈ I, c • C j (q j))+loc)
    (hh : Ghat = w+(∑ j ∈ I, c • a j)+(∑ j ∈ I, c • b j)-RA-RC)
    (hA : ‖∑ j ∈ I, c • (A j (ghat j)-a j)‖ ≤ W)
    (hC : ‖∑ j ∈ I, c • (C j (qhat j)-b j)‖ ≤ W)
    (hRA : ‖RA‖ ≤ B) (hRC : ‖RC‖ ≤ B) (hLoc : ‖loc‖ ≤ U) :
    ∃ R : G, G₀-Ghat = (∑ j ∈ I, c • A j (g j-ghat j))+
      (∑ j ∈ I, c • C j (q j-qhat j))+R ∧ ‖R‖ ≤ 2*W+2*B+U := by
  refine ⟨(∑ j ∈ I, c • (A j (ghat j)-a j))+(∑ j ∈ I, c • (C j (qhat j)-b j))+RA+RC+loc,?_,?_⟩
  · simpa only [add_zero] using nativeForwardError_exactPrefix I c A C g ghat q qhat a b
      G₀ Ghat w 0 loc RA RC (by simpa only [add_zero] using he) hh
  · exact nativeTraining_forwardRemainderBound c I A C ghat qhat a b RA RC loc B W U
      hA hC hRA hRC hLoc

theorem nativeTraining_adjointComparisonRow
    (I : Finset ι) (c : ℝ) (A : ι → H →L[ℝ] H) (B : ι → G →L[ℝ] H) (D : ι → P →L[ℝ] H)
    (term : G →L[ℝ] H) (gT ghatT : G)
    (h hhat : ι → H) (g ghat : ι → G) (q qhat : ι → P) (a b d : ι → H)
    (H₀ Hhat w RA RB RD loc : H) (W P0 U : ℝ)
    (he : H₀ = term gT+w+(∑ j ∈ I, c • A j (h j))+
      (∑ j ∈ I, c • B j (g j))+(∑ j ∈ I, c • D j (q j))+loc)
    (hh : Hhat = term ghatT+w+(∑ j ∈ I, c • a j)+(∑ j ∈ I, c • b j)+
      (∑ j ∈ I, c • d j)-RA-RB-RD)
    (hA : ‖∑ j ∈ I, c • (A j (hhat j)-a j)‖ ≤ W)
    (hB : ‖∑ j ∈ I, c • (B j (ghat j)-b j)‖ ≤ W)
    (hD : ‖∑ j ∈ I, c • (D j (qhat j)-d j)‖ ≤ W)
    (hRA : ‖RA‖ ≤ P0) (hRB : ‖RB‖ ≤ P0) (hRD : ‖RD‖ ≤ P0) (hLoc : ‖loc‖ ≤ U) :
    ∃ R : H, H₀-Hhat = term (gT-ghatT)+(∑ j ∈ I, c • A j (h j-hhat j))+
      (∑ j ∈ I, c • B j (g j-ghat j))+(∑ j ∈ I, c • D j (q j-qhat j))+R ∧
      ‖R‖ ≤ 3*W+3*P0+U := by
  refine ⟨(∑ j ∈ I, c • (A j (hhat j)-a j))+(∑ j ∈ I, c • (B j (ghat j)-b j))+
    (∑ j ∈ I, c • (D j (qhat j)-d j))+RA+RB+RD+loc,?_,?_⟩
  · simpa only [add_zero] using nativeAdjointError_exactSuffix I c A B D term gT ghatT
      h hhat g ghat q qhat a b d H₀ Hhat w 0 loc RA RB RD
      (by simpa only [add_zero] using he) hh
  · exact nativeTraining_adjointRemainderBound c I A B D hhat ghat qhat a b d RA RB RD loc P0 W U
      hA hB hD hRA hRB hRD hLoc

end CompositionalNetwork.CLT

