module

public import CompositionalNetwork.Continuum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Depth and parameter stability of the actual continuum velocity

The actual adjoint-residual integral in (9) inherits the uniform
depth Lipschitz estimates of the solved forward/adjoint equations.
Bounds are only required almost everywhere under the data law.
-/

namespace CompositionalNetwork

open MeasureTheory Filter

variable {X Z Θ : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
variable {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ]

/-- Joint depth/parameter Lipschitz control of the original coordinate
velocity. (M) bounds the adjoint and (K_z,K_p) bound depth increments
in the forward and adjoint data paths; (C_0,D) bound the parameter
Jacobian and its changes across state and parameter. -/
theorem norm_continuumCoordinateVelocity_sub_le
    (φ : Z → Θ → Z) (z : ℝ → X → Z) (p : ℝ → X → Z → Z)
    {C₀ D M Kz Kp : ℝ} (hC₀ : 0 ≤ C₀) (hD : 0 ≤ D)
    (hJ : ∀ w a, ‖fderiv ℝ (φ w) a‖ ≤ C₀)
    (hJL : ∀ w w' a b, ‖fderiv ℝ (φ w) a - fderiv ℝ (φ w') b‖ ≤
      D * (‖w - w'‖ + ‖a - b‖))
    (hMeas : ∀ (s : Depth) (a : Θ), AEStronglyMeasurable
      (fun xy : X × Z => (fderiv ℝ (φ (z s xy.1)) a).adjoint (p s xy.1 xy.2)) ρ)
    (hP : ∀ s : Depth, ∀ᵐ xy ∂ρ, ‖p s xy.1 xy.2‖ ≤ M)
    (r s : Depth)
    (hZLip : ∀ᵐ xy ∂ρ, ‖z r xy.1 - z s xy.1‖ ≤ Kz * |(r : ℝ) - (s : ℝ)|)
    (hPLip : ∀ᵐ xy ∂ρ, ‖p r xy.1 xy.2 - p s xy.1 xy.2‖ ≤ Kp * |(r : ℝ) - (s : ℝ)|)
    (a b : Θ) :
    ‖continuumCoordinateVelocity ρ φ z p r a - continuumCoordinateVelocity ρ φ z p s b‖ ≤
      (M * D) * ‖a - b‖ + (M * D * Kz + C₀ * Kp) * |(r : ℝ) - (s : ℝ)| := by
  let F (s : Depth) (a : Θ) (xy : X × Z) : Θ :=
    (fderiv ℝ (φ (z s xy.1)) a).adjoint (p s xy.1 xy.2)
  have hFit (s : Depth) (a : Θ) : Integrable (F s a) ρ := by
    apply Integrable.of_bound (hMeas s a) (C₀ * M)
    filter_upwards [hP s] with xy hxy
    apply ContinuousLinearMap.le_opNorm _ _ |>.trans
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul (hJ _ _) hxy (norm_nonneg _) hC₀
  have hFinal : ∀ᵐ xy ∂ρ, ‖F r a xy - F s b xy‖ ≤
      (M * D) * ‖a - b‖ + (M * D * Kz + C₀ * Kp) * |(r : ℝ) - (s : ℝ)| := by
    filter_upwards [hP r, hZLip, hPLip] with xy hPr hz hp
    let A := fderiv ℝ (φ (z r xy.1)) a
    let B := fderiv ℝ (φ (z s xy.1)) b
    let u := p r xy.1 xy.2
    let v := p s xy.1 xy.2
    have hForm : F r a xy - F s b xy =
        (A - B).adjoint u + B.adjoint (u - v) := by
      simp only [F, A, B, u, v, map_sub, ContinuousLinearMap.sub_apply]
      abel
    rw [hForm]
    calc
      _ ≤ ‖(A - B).adjoint u‖ + ‖B.adjoint (u - v)‖ := norm_add_le _ _
      _ ≤ ‖A - B‖ * ‖u‖ + ‖B‖ * ‖u - v‖ := by
        simpa only [ContinuousLinearMap.adjoint.norm_map] using
          add_le_add ((A - B).adjoint.le_opNorm u) (B.adjoint.le_opNorm (u - v))
      _ ≤ (D * (Kz * |(r : ℝ) - (s : ℝ)| + ‖a - b‖)) * M +
          C₀ * (Kp * |(r : ℝ) - (s : ℝ)|) := by
        have hAB : ‖A - B‖ ≤ D * (Kz * |(r : ℝ) - (s : ℝ)| + ‖a - b‖) :=
          (hJL _ _ _ _).trans (mul_le_mul_of_nonneg_left (add_le_add hz le_rfl) hD)
        exact add_le_add (mul_le_mul hAB hPr (norm_nonneg _) ((norm_nonneg _).trans hAB))
          (mul_le_mul (hJ _ _) hp (norm_nonneg _) hC₀)
      _ = _ := by ring
  have hS := norm_integral_le_of_norm_le_const (μ := ρ) hFinal
  rw [integral_sub (hFit r a) (hFit s b)] at hS
  change ‖-(∫ xy, F r a xy ∂ρ) - -(∫ xy, F s b xy ∂ρ)‖ ≤ _
  rw [show -(∫ xy, F r a xy ∂ρ) - -(∫ xy, F s b xy ∂ρ) =
    -((∫ xy, F r a xy ∂ρ) - (∫ xy, F s b xy ∂ρ)) by abel, norm_neg]
  simpa using hS

end CompositionalNetwork
