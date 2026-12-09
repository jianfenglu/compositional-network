module

public import CompositionalNetwork.ContinuumVelocityBound
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-!
# Fixed-law continuity of the literal data-averaged velocity

Depth continuity of the forward/adjoint paths and a data-integrable
uniform bound give joint continuity in depth and parameter. No depth
Lipschitz assumption on arbitrary trial laws is required here.
-/

namespace CompositionalNetwork

open MeasureTheory Filter

variable {X Z Θ : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
variable {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ]

/-- The velocity of one fixed law is a continuous function of its depth
and argument whenever the genuinely integrated profiles have common
pointwise envelopes. -/
theorem continuous_continuumCoordinateVelocity_of_profiles
    (φ : Z → Θ → Z) (z : ℝ → X → Z) (p : ℝ → X → Z → Z)
    (hJcont : Continuous (fun x : Z × Θ => fderiv ℝ (φ x.1) x.2))
    (hz : ∀ x, Continuous (fun s : Depth => z s x))
    (hp : ∀ x y, Continuous (fun s : Depth => p s x y))
    {C M : ℝ}
    (hJ : ∀ w a, ‖fderiv ℝ (φ w) a‖ ≤ C)
    (hMeas : ∀ (s : Depth) (a : Θ), AEStronglyMeasurable
      (fun xy : X × Z => (fderiv ℝ (φ (z s xy.1)) a).adjoint (p s xy.1 xy.2)) ρ)
    (hP : ∀ᵐ xy : X × Z ∂ρ, ∀ s : Depth, ‖p s xy.1 xy.2‖ ≤ M)
    (hC : 0 ≤ C) :
    Continuous (fun w : Depth × Θ => continuumCoordinateVelocity ρ φ z p w.1 w.2) := by
  unfold continuumCoordinateVelocity
  apply Continuous.neg
  apply continuous_of_dominated (bound := fun _ => C * M)
  · intro w
    exact hMeas w.1 w.2
  · intro w
    filter_upwards [hP] with xy hxy
    have H := (ContinuousLinearMap.adjoint (fderiv ℝ (φ (z w.1 xy.1)) w.2)).le_opNorm
      (p w.1 xy.1 xy.2)
    rw [ContinuousLinearMap.adjoint.norm_map] at H
    exact H.trans (mul_le_mul (hJ _ _) (hxy w.1) (norm_nonneg _) hC)
  · exact integrable_const _
  · exact Eventually.of_forall fun xy =>
      ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Θ) (F := Z)).continuous.comp
        (hJcont.comp (((hz xy.1).comp continuous_fst).prodMk continuous_snd))).clm_apply
        ((hp xy.1 xy.2).comp continuous_fst)

/-- Uniform bound for the original data integral. -/
theorem norm_continuumCoordinateVelocity_le
    (φ : Z → Θ → Z) (z : ℝ → X → Z) (p : ℝ → X → Z → Z)
    {C M : ℝ} (hC : 0 ≤ C)
    (hJ : ∀ w a, ‖fderiv ℝ (φ w) a‖ ≤ C)
    (s : Depth) (a : Θ)
    (hP : ∀ᵐ xy : X × Z ∂ρ, ‖p s xy.1 xy.2‖ ≤ M) :
    ‖continuumCoordinateVelocity ρ φ z p s a‖ ≤ C * M := by
  unfold continuumCoordinateVelocity
  rw [norm_neg]
  have H : ∀ᵐ xy : X × Z ∂ρ,
      ‖(fderiv ℝ (φ (z s xy.1)) a).adjoint (p s xy.1 xy.2)‖ ≤ C * M := by
    filter_upwards [hP] with xy hxy
    have H := (ContinuousLinearMap.adjoint (fderiv ℝ (φ (z s xy.1)) a)).le_opNorm
      (p s xy.1 xy.2)
    rw [ContinuousLinearMap.adjoint.norm_map] at H
    exact H.trans (mul_le_mul (hJ _ _) hxy (norm_nonneg _) hC)
  simpa using norm_integral_le_of_norm_le_const (μ := ρ) H

end CompositionalNetwork
