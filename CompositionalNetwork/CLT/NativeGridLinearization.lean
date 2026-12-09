import CompositionalNetwork.CLT.NativeFiniteFluctuation
import CompositionalNetwork.CLT.ActualRemainderDataRows
import CompositionalNetwork.CLT.RemainderCellDiscretization

/-! Exact substitutions into the actual finite forward and adjoint
recurrences of C.7. No stochastic comparison is used in these identities. -/

namespace CompositionalNetwork.CLT

open Set MeasureTheory
open scoped ENNReal NNReal Interval

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

private theorem inverseSqrtWidth_sq (L : ℕ+) :
    (Real.sqrt (L.val : ℝ))⁻¹ ^ 2 = (L.val : ℝ)⁻¹ := by
  rw [inv_pow, sqrtWidth_sq]

private theorem cellRescaleIdentity (L : ℕ+) (j : Fin L) :
    Real.sqrt (L.val : ℝ) * (llnDepthGrid L j.succ - llnDepthGrid L j.castSucc) =
      (Real.sqrt (L.val : ℝ))⁻¹ := by
  rw [llnDepthGrid_succ_sub_castSucc, sqrtWidth_mul_inv_width]

variable {T : ℝ} {ρ : Measure (X × Z)} {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
variable {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
variable {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
variable {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
variable {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
variable (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
variable (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (L : ℕ+) (θ a : Fin L → Θ)

set_option maxHeartbeats 1200000 in
include hReg h ht in
/-- Revised (262), with the original finite forward fluctuation and
literal unrounded depth cell. -/
theorem forwardGridFluctuation_linearized (j : Fin L) (x : X)
    (hF : IntervalIntegrable (fun r => fluctuationForwardDrift φ (μ t) (z t) r x) volume
      (llnDepthGrid L j.castSucc) (llnDepthGrid L j.succ)) :
    let G := forwardGridFluctuation L V φ θ (z t)
    let Q := parameterGridFluctuation L θ a
    let c := Real.sqrt (L.val:ℝ)
    let δ := c⁻¹
    let s := llnDepthGrid L j.castSucc
    let u := z t s x
    let f := fun r => fluctuationForwardDrift φ (μ t) (z t) r x
    G j.succ x - G j.castSucc x =
      δ • (φ u (a j) - f s) +
      (L.val : ℝ)⁻¹ • (continuumStatePartial φ u (a j) (G j.castSucc x) +
        continuumParameterPartial φ u (a j) (Q j)) +
      forwardTaylorRemainderRaw φ (z t s) (G j.castSucc) (a j) (Q j) δ x +
      scaledCellRemainder f s (llnDepthGrid L j.succ) c := by
  dsimp only
  let G := forwardGridFluctuation L V φ θ (z t)
  let Q := parameterGridFluctuation L θ a
  let c := Real.sqrt (L.val : ℝ)
  let δ := c⁻¹
  let s := llnDepthGrid L j.castSucc
  let f := fun r => fluctuationForwardDrift φ (μ t) (z t) r x
  let F := φ (z t s x + δ • G j.castSucc x) (a j + δ • Q j)
  have he : G j.succ x - G j.castSucc x = δ • F - c • (∫ r in s..llnDepthGrid L j.succ, f r) :=
    forwardGridFluctuation_step hReg h t ht L θ a j x
  rw [he, scaledCellSplit f F (cellRescaleIdentity L j) hF]
  unfold forwardTaylorRemainderRaw
  rw [← inverseSqrtWidth_sq L]
  change δ • (F - f s) + scaledCellRemainder f s (llnDepthGrid L j.succ) c =
    δ • (φ (z t s x) (a j) - f s) +
    δ ^ 2 • (continuumStatePartial φ (z t s x) (a j) (G j.castSucc x) +
      continuumParameterPartial φ (z t s x) (a j) (Q j)) +
    δ • (F - φ (z t s x) (a j) - δ • (continuumStatePartial φ (z t s x) (a j) (G j.castSucc x) +
      continuumParameterPartial φ (z t s x) (a j) (Q j))) +
    scaledCellRemainder f s (llnDepthGrid L j.succ) c
  simp only [smul_sub, smul_smul, pow_two]
  abel

set_option maxHeartbeats 1800000 in
include hReg h ht in
/-- Revised (268), retaining the exact strict suffix (H_{ell+1}). -/
theorem adjointGridFluctuation_linearized (hφ : ∀ a, Differentiable ℝ (fun z => φ z a))
    (j : Fin L) (x : X) (y : Z)
    (hP : IntervalIntegrable (fun r => fluctuationAdjointDrift φ (μ t) (z t) (p t) r x y) volume
      (llnDepthGrid L j.castSucc) (llnDepthGrid L j.succ)) :
    let G := forwardGridFluctuation L V φ θ (z t)
    let H := adjointGridFluctuation L V φ hφ θ (p t)
    let Q := parameterGridFluctuation L θ a
    let c := Real.sqrt (L.val:ℝ)
    let δ := c⁻¹
    let s := llnDepthGrid L j.castSucc
    let s' := llnDepthGrid L j.succ
    let u := z t s x
    let J := Function.uncurry (continuumStatePartial φ)
    let f := fun r => fluctuationAdjointDrift φ (μ t) (z t) (p t) r x y
    H j.castSucc x y - H j.succ x y =
      δ • ((J (u,a j)).adjoint (p t s x y) - f s) +
      (L.val : ℝ)⁻¹ • ((J (u,a j)).adjoint (H j.succ x y) +
        (fderiv ℝ J (u,a j) (G j.castSucc x,Q j)).adjoint (p t s x y)) +
      adjointTaylorRemainderRaw φ (z t s) (G j.castSucc) (a j) (Q j)
        (fun xy => p t s xy.1 xy.2) (fun xy => p t s' xy.1 xy.2)
        (fun xy => H j.succ xy.1 xy.2) δ (x,y) +
      scaledCellRemainder f s s' c := by
  dsimp only
  let G := forwardGridFluctuation L V φ θ (z t)
  let H := adjointGridFluctuation L V φ hφ θ (p t)
  let Q := parameterGridFluctuation L θ a
  let c := Real.sqrt (L.val : ℝ)
  let δ := c⁻¹
  let s := llnDepthGrid L j.castSucc
  let s' := llnDepthGrid L j.succ
  let f := fun r => fluctuationAdjointDrift φ (μ t) (z t) (p t) r x y
  let J := Function.uncurry (continuumStatePartial φ)
  let P := p t s x y
  let v := H j.succ x y
  let d := fderiv ℝ J (z t s x,a j) (G j.castSucc x,Q j)
  let J₀ := J (z t s x,a j)
  let F := (J ((z t s x,a j) + δ • (G j.castSucc x,Q j))).adjoint (p t s' x y + δ • v)
  have he : H j.castSucc x y - H j.succ x y = δ • F - c • (∫ r in s..s', f r) :=
    adjointGridFluctuation_step hReg h t ht L θ a hφ j x y
  rw [he, scaledCellSplit f F (cellRescaleIdentity L j) hP]
  unfold adjointTaylorRemainderRaw transposeRowRemainder
  rw [← inverseSqrtWidth_sq L]
  change δ • (F - f s) + scaledCellRemainder f s s' c =
    δ • (J₀.adjoint P - f s) + δ ^ 2 • (J₀.adjoint v + d.adjoint P) +
    δ • (F - J₀.adjoint P - δ • (J₀.adjoint v + d.adjoint P)) +
    scaledCellRemainder f s s' c
  simp only [smul_sub, smul_smul, pow_two]
  abel

end CompositionalNetwork.CLT
