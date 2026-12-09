import CompositionalNetwork.CLT.NativeTrainingGridTelescoping
import CompositionalNetwork.CLT.NativeTrainingErrorRowAlgebra

/-! Shared initialization cancels before estimating native C.12 errors.
This pure summation bridge keeps the same exact rows for later bounds. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory
open scoped ENNReal NNReal BigOperators

variable {G H P : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The finite, not limiting, paths can be written exactly using the original
affine initialization and the same local sampled Jacobians in C.12. -/
theorem nativeTraining_sum_actualRows
    (L : ℕ+) (g : Fin (L.val+1) → G) (h : Fin (L.val+1) → H) (q : Fin L → P)
    (wg : Fin (L.val+1) → G) (wh : Fin (L.val+1) → H)
    (A : Fin L → G →L[ℝ] G) (C : Fin L → P →L[ℝ] G)
    (At : Fin L → H →L[ℝ] H) (B : Fin L → G →L[ℝ] H) (D : Fin L → P →L[ℝ] H)
    (J : G →L[ℝ] H) (RZ : Fin L → G) (RP : Fin L → H)
    (hz : g 0=0) (hwz : wg 0=0) (hp : h (Fin.last L.val)=J (g (Fin.last L.val)))
    (hgz : ∀ j, g j.succ-g j.castSucc = wg j.succ-wg j.castSucc +
      (L.val : ℝ)⁻¹ • (A j (g j.castSucc)+C j (q j))+RZ j)
    (hhp : ∀ j, h j.castSucc-h j.succ = wh j.succ-wh j.castSucc +
      (L.val : ℝ)⁻¹ • (At j (h j.succ)+B j (g j.castSucc)+D j (q j))+RP j) :
    ∀ i : Fin (L.val+1),
      let I₀ := (Finset.univ : Finset (Fin L)).filter (fun j => j.val < i.val)
      let I₁ := (Finset.univ : Finset (Fin L)).filter (fun j => i.val ≤ j.val)
      let b := (L.val : ℝ)⁻¹
      g i = wg i+(∑ j ∈ I₀, b • A j (g j.castSucc))+
        (∑ j ∈ I₀, b • C j (q j))+(∑ j ∈ I₀, RZ j) ∧
      h i = J (g (Fin.last L.val))+(wh (Fin.last L.val)-wh i)+
        (∑ j ∈ I₁, b • At j (h j.succ))+
        (∑ j ∈ I₁, b • B j (g j.castSucc))+
        (∑ j ∈ I₁, b • D j (q j))+(∑ j ∈ I₁, RP j) := by
  let U : Fin (L.val+1) → G := fun i => g i-wg i
  let V : Fin (L.val+1) → H := fun i => h i+wh i
  let b := (L.val : ℝ)⁻¹
  have huw : U 0 = 0 := by simp [U,hz,hwz]
  have hvw : V (Fin.last L.val)=J (g (Fin.last L.val))+wh (Fin.last L.val) := by dsimp [V]; rw [hp]
  have huv (j : Fin L) : U j.succ-U j.castSucc = b • (A j (g j.castSucc)+C j (q j))+RZ j := by
    change (g j.succ-wg j.succ)-(g j.castSucc-wg j.castSucc)=_
    calc
      _ = (g j.succ-g j.castSucc)-(wg j.succ-wg j.castSucc) := by abel
      _ = _ := by rw [hgz j]; abel
  have hvv (j : Fin L) : V j.castSucc-V j.succ = b • (At j (h j.succ)+B j (g j.castSucc)+D j (q j))+RP j := by
    change (h j.castSucc+wh j.castSucc)-(h j.succ+wh j.succ)=_
    calc
      _ = (h j.castSucc-h j.succ)-(wh j.succ-wh j.castSucc) := by abel
      _ = _ := by rw [hhp j]; abel
  intro i
  dsimp only
  constructor
  · have he := nativeTraining_prefix_sum L U _ 0 huw huv i
    dsimp [U] at he
    simp only [smul_add,Finset.sum_add_distrib,zero_add] at he
    calc
      _ = (g i-wg i)+wg i := by abel
      _ = _ := by rw [he]; abel
  · have he := nativeTraining_suffix_sum L V _ _ hvw hvv i
    dsimp [V] at he
    simp only [smul_add,Finset.sum_add_distrib] at he
    calc
      _ = (h i+wh i)-wh i := by abel
      _ = _ := by rw [he]; abel

end CompositionalNetwork.CLT

