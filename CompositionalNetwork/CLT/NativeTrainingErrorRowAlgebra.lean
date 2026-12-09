import CompositionalNetwork.CLT.NativeTrainingGridComparison

/-! Exact cancellation of the common sampling field and physical terminal lift
in native C.12. The population rows here are vectors: the same-label
parameter response is not incorrectly factored out of its expectation. -/
namespace CompositionalNetwork.CLT
open scoped BigOperators

variable {ι E F P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem nativeWeightedRow_difference (I : Finset ι) (c : ℝ)
    (J : ι → E →L[ℝ] F) (g ghat : ι → E) (avg : ι → F) :
    (∑ j ∈ I, c • J j (g j))-(∑ j ∈ I, c • avg j) =
      (∑ j ∈ I, c • J j (g j-ghat j)) +
      ∑ j ∈ I, c • (J j (ghat j)-avg j) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_sub,smul_sub]
  abel

theorem nativeForwardError_exactPrefix (I : Finset ι) (c : ℝ)
    (J : ι → E →L[ℝ] E) (K : ι → P →L[ℝ] E)
    (g ghat : ι → E) (q qhat : ι → P) (avA avC : ι → E)
    (G Ghat w d loc RA RC : E)
    (hG : G = w+(∑ j ∈ I, c • J j (g j))+
      (∑ j ∈ I, c • K j (q j))+d+loc)
    (hGh : Ghat = w+(∑ j ∈ I, c • avA j)+(∑ j ∈ I, c • avC j)-RA-RC) :
    G-Ghat = (∑ j ∈ I, c • J j (g j-ghat j))+
      (∑ j ∈ I, c • K j (q j-qhat j))+
      ((∑ j ∈ I, c • (J j (ghat j)-avA j))+
        (∑ j ∈ I, c • (K j (qhat j)-avC j))+RA+RC+d+loc) := by
  have hA := nativeWeightedRow_difference I c J g ghat avA
  have hC := nativeWeightedRow_difference I c K q qhat avC
  rw [hG,hGh]
  calc
    _ = ((∑ j ∈ I, c • J j (g j))-(∑ j ∈ I, c • avA j))+
      ((∑ j ∈ I, c • K j (q j))-(∑ j ∈ I, c • avC j))+RA+RC+d+loc := by abel
    _ = _ := by rw [hA,hC]; abel

/-- Supply outgoing h and hhat to the A row, and incoming g/q to the other rows. -/
theorem nativeAdjointError_exactSuffix (I : Finset ι) (c : ℝ)
    (A : ι → F →L[ℝ] F) (B : ι → E →L[ℝ] F) (D : ι → P →L[ℝ] F)
    (term : E →L[ℝ] F) (gT ghatT : E)
    (h hhat : ι → F) (g ghat : ι → E) (q qhat : ι → P) (avA avB avD : ι → F)
    (H Hhat w d loc RA RB RD : F)
    (hH : H = term gT+w+(∑ j ∈ I, c • A j (h j))+
      (∑ j ∈ I, c • B j (g j))+(∑ j ∈ I, c • D j (q j))+d+loc)
    (hHh : Hhat = term ghatT+w+(∑ j ∈ I, c • avA j)+
      (∑ j ∈ I, c • avB j)+(∑ j ∈ I, c • avD j)-RA-RB-RD) :
    H-Hhat = term (gT-ghatT)+(∑ j ∈ I, c • A j (h j-hhat j))+
      (∑ j ∈ I, c • B j (g j-ghat j))+(∑ j ∈ I, c • D j (q j-qhat j))+
      ((∑ j ∈ I, c • (A j (hhat j)-avA j))+
        (∑ j ∈ I, c • (B j (ghat j)-avB j))+
        (∑ j ∈ I, c • (D j (qhat j)-avD j))+RA+RB+RD+d+loc) := by
  have hA := nativeWeightedRow_difference I c A h hhat avA
  have hB := nativeWeightedRow_difference I c B g ghat avB
  have hD := nativeWeightedRow_difference I c D q qhat avD
  rw [hH,hHh,map_sub]
  calc
    _ = term gT-term ghatT+
      ((∑ j ∈ I, c • A j (h j))-(∑ j ∈ I, c • avA j))+
      ((∑ j ∈ I, c • B j (g j))-(∑ j ∈ I, c • avB j))+
      ((∑ j ∈ I, c • D j (q j))-(∑ j ∈ I, c • avD j))+RA+RB+RD+d+loc := by abel
    _ = _ := by rw [hA,hB,hD]; abel

end CompositionalNetwork.CLT
