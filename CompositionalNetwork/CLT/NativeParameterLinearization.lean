import CompositionalNetwork.CLT.NativeFiniteFluctuation
import CompositionalNetwork.CLT.ActualRemainderDataRows

/-! Exact substitution in the original parameter fluctuation ODE,
with the nonlinear Taylor term left inside the original data Bochner
integral. -/

namespace CompositionalNetwork.CLT

open Set MeasureTheory
open scoped NNReal ENNReal

variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Linearization commutes with the real Bochner expectation, at the
actual inverse fluctuation scale, rather than an unverified formal sum. -/
theorem parameterRemainder_integral_split
    {ξ : Measure Ω} {c : ℝ} (hc : c ≠ 0)
    (new old lin : Ω → E) (hn : Integrable new ξ) (ho : Integrable old ξ) (hl : Integrable lin ξ) :
    c • (-(∫ ω, new ω ∂ξ) - -(∫ ω, old ω ∂ξ)) =
      -(∫ ω, lin ω ∂ξ) + (∫ ω, (-c) • (new ω - old ω - c⁻¹ • lin ω) ∂ξ) := by
  have hi := integral_sub (hn.sub ho) (hl.smul c⁻¹)
  simp only [Pi.sub_apply, Pi.smul_apply] at hi
  rw [integral_smul, hi, integral_sub hn ho, integral_smul, smul_sub, smul_sub]
  have hc' : (-c) * c⁻¹ = -1 := by rw [neg_mul, mul_inv_cancel₀ hc]
  simp only [smul_sub, smul_neg, smul_smul, hc', neg_one_smul]
  simp only [neg_smul]
  abel

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] [ProperSpace Θ]

set_option maxHeartbeats 1500000 in
/-- Revised (276), prior to identifying the sum of its three linear data
terms as the already verified physical M and F. -/
theorem parameterGridFluctuation_linearized
    {T : ℝ} (ρ : Measure (X × Z)) [IsProbabilityMeasure ρ]
    (hρ : IsCompact ρ.support) (L : ℕ+) (V : X →L[ℝ] Z) (φ : Z → Θ → Z)
    (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (z : ℝ → ℝ → X → Z) (p : ℝ → ℝ → X → Z → Z)
    (θ a : ℝ → Fin L → Θ) (t : ℝ) (j : Fin L)
    (hθ : HasDerivWithinAt θ (layerVelocity ρ hρ L V φ hφ (θ t)) (Icc 0 T) t)
    (ha : HasDerivWithinAt (fun u => a u j)
      (continuumCoordinateVelocity ρ φ (z t) (p t) (layerDepth L j) (a t j)) (Icc 0 T) t) :
    let hDiff : ∀ a, Differentiable ℝ (fun z => φ z a) := fun a =>
      hφ.differentiable_one.comp (differentiable_id.prodMk (differentiable_const (c:=a)))
    let G := forwardGridFluctuation L V φ (θ t) (z t)
    let H := adjointGridFluctuation L V φ hDiff (θ t) (p t)
    let Q := parameterGridFluctuation L (θ t) (a t)
    let c := Real.sqrt (L.val:ℝ)
    let δ := c⁻¹
    let s := llnDepthGrid L j.castSucc
    let s' := llnDepthGrid L j.succ
    let J := Function.uncurry (continuumParameterPartial φ)
    let b := a t j
    let new (xy : X × Z) := (J (z t s xy.1 + δ • G j.castSucc xy.1, b + δ • Q j)).adjoint
      (p t s' xy.1 xy.2 + δ • H j.succ xy.1 xy.2)
    let old (xy : X × Z) := (J (z t s xy.1,b)).adjoint (p t s xy.1 xy.2)
    let lin (xy : X × Z) := (J (z t s xy.1,b)).adjoint (H j.succ xy.1 xy.2) +
      (fderiv ℝ J (z t s xy.1,b) (G j.castSucc xy.1,Q j)).adjoint (p t s xy.1 xy.2)
    Integrable new ρ → Integrable old ρ → Integrable lin ρ →
    HasDerivWithinAt (fun u => parameterGridFluctuation L (θ u) (a u) j)
      (-(∫ xy, lin xy ∂ρ) +
        ∫ xy, parameterTaylorRemainderRaw φ (z t s) (G j.castSucc) b (Q j)
          (fun xy => p t s xy.1 xy.2) (fun xy => p t s' xy.1 xy.2)
          (fun xy => H j.succ xy.1 xy.2) δ xy ∂ρ) (Icc 0 T) t := by
  dsimp only
  intro hn ho hl
  have hD := parameterGridFluctuation_hasDerivWithinAt ρ hρ L V φ hφ z p θ a t j hθ ha
  have hG : llnDepthGrid L j.castSucc = ((layerDepth L j : Depth) : ℝ) := rfl
  dsimp only at hD
  rw [continuumCoordinateVelocity, ← hG] at hD
  have hf := parameterRemainder_integral_split (sqrtWidth_ne_zero L) _ _ _ hn ho hl
  simp only [parameterTaylorRemainderRaw, transposeRowRemainder, inv_inv, Prod.smul_mk, Prod.mk_add_mk]
  rw [← hf]
  exact hD

end CompositionalNetwork.CLT
