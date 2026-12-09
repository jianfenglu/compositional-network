module

public import CompositionalNetwork.ContinuumSelfConsistent

@[expose] public section

/-!
# Finite-horizon assembly of the exact continuum equations

This connects the abstract displacement-space ODE with the original
averaged-residual forward and adjoint equations and their original data
velocity. The remaining hypotheses are analytic estimates for those
profiles, not an assumed solution of the nonlinear law evolution.
-/

namespace CompositionalNetwork

open MeasureTheory Set Metric
open scoped BoundedContinuousFunction

variable {X Z Θ : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]

/-- The exact finite-horizon forward, adjoint and nonlinear path-law
equations with original labels γ distributed according to μ₀. -/
structure FiniteContinuumPathLawSolution
    (T : ℝ) (ρ : Measure (X × Z)) (V : X →L[ℝ] Z) (φ : Z → Θ → Z)
    (μ₀ : Measure (ParameterPath Θ)) (μ : ℝ → Measure (ParameterPath Θ))
    (Ψ : ℝ → ParameterPath Θ → ParameterPath Θ)
    (z : ℝ → ℝ → X → Z) (p : ℝ → ℝ → X → Z → Z) : Prop where
  init : ∀ γ, Ψ 0 γ = γ
  initialLaw : μ 0 = μ₀
  continuousPath : Continuous (fun x : Icc (0 : ℝ) T × ParameterPath Θ => Ψ x.1 x.2)
  law : ∀ t ∈ Icc (0 : ℝ) T, μ t = μ₀.map (Ψ t)
  forward : ∀ t ∈ Icc (0 : ℝ) T, ContinuumForward V φ (μ t) (z t)
  adjoint : ∀ t ∈ Icc (0 : ℝ) T, ContinuumAdjoint φ (μ t) (z t) (p t)
  velocityContinuous : ∀ t ∈ Icc (0 : ℝ) T, ∀ γ : ParameterPath Θ,
    Continuous (fun s => continuumCoordinateVelocity ρ φ (z t) (p t) s (γ s))
  characteristic : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (γ : ParameterPath Θ),
    HasDerivWithinAt (fun u => Ψ u γ)
      ⟨fun s => continuumCoordinateVelocity ρ φ (z t) (p t) s (Ψ t γ s),
        velocityContinuous t ht (Ψ t γ)⟩ (Icc 0 T) t

/-- Feed the solved fixed-law equations and genuine velocity stability
into the displacement Picard solver. No initial support bound on μ₀.
Existence is on a finite horizon; the coordinate velocity bounds are
required only along displacement laws of μ₀ (one can choose the
fixed-law profiles arbitrarily off that class). -/
theorem exists_finiteContinuumPathLawSolution_of_profiles
    (ρ : Measure (X × Z)) (V : X →L[ℝ] Z) (φ : Z → Θ → Z)
    (μ₀ : Measure (ParameterPath Θ))
    (z : Measure (ParameterPath Θ) → ℝ → X → Z)
    (p : Measure (ParameterPath Θ) → ℝ → X → Z → Z)
    {T B K Kμ : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B) (hK : 0 ≤ K) (hKμ : 0 ≤ Kμ)
    (hz : ∀ u : ParameterPath Θ →ᵇ ParameterPath Θ,
      ContinuumForward V φ (displacementLaw μ₀ u) (z (displacementLaw μ₀ u)))
    (hp : ∀ u : ParameterPath Θ →ᵇ ParameterPath Θ,
      ContinuumAdjoint φ (displacementLaw μ₀ u) (z (displacementLaw μ₀ u)) (p (displacementLaw μ₀ u)))
    (hContinuous : ∀ μ : Measure (ParameterPath Θ), ∀ γ : ParameterPath Θ,
      Continuous (fun s => continuumCoordinateVelocity ρ φ (z μ) (p μ) s (γ s)))
    (hBound : ∀ (u : ParameterPath Θ →ᵇ ParameterPath Θ) s a,
      ‖continuumCoordinateVelocity ρ φ (z (displacementLaw μ₀ u))
        (p (displacementLaw μ₀ u)) s a‖ ≤ B)
    (hSpace : ∀ (u : ParameterPath Θ →ᵇ ParameterPath Θ) s a b,
      ‖continuumCoordinateVelocity ρ φ (z (displacementLaw μ₀ u)) (p (displacementLaw μ₀ u)) s a -
        continuumCoordinateVelocity ρ φ (z (displacementLaw μ₀ u)) (p (displacementLaw μ₀ u)) s b‖ ≤
        K * ‖a - b‖)
    (hLaw : ∀ (u v : ParameterPath Θ →ᵇ ParameterPath Θ) s a,
      ‖continuumCoordinateVelocity ρ φ (z (displacementLaw μ₀ u)) (p (displacementLaw μ₀ u)) s a -
        continuumCoordinateVelocity ρ φ (z (displacementLaw μ₀ v)) (p (displacementLaw μ₀ v)) s a‖ ≤
        Kμ * ‖u - v‖) :
    ∃ μ Ψ zt pt, FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ zt pt := by
  let v (μ : Measure (ParameterPath Θ)) (s : Depth) (a : Θ) :=
    continuumCoordinateVelocity ρ φ (z μ) (p μ) s a
  let w (μ : Measure (ParameterPath Θ)) (γ : ParameterPath Θ) : ParameterPath Θ :=
    ⟨fun s => v μ s (γ s), hContinuous μ γ⟩
  have hwb (u : ParameterPath Θ →ᵇ ParameterPath Θ) (a : ParameterPath Θ) :
      ‖w (displacementLaw μ₀ u) a‖ ≤ B :=
    (ContinuousMap.norm_le _ hB).mpr fun s => hBound u s (a s)
  have hws (u : ParameterPath Θ →ᵇ ParameterPath Θ) (a b : ParameterPath Θ) :
      ‖w (displacementLaw μ₀ u) a - w (displacementLaw μ₀ u) b‖ ≤ K * ‖a - b‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg hK (norm_nonneg (a - b)))).mpr
    intro s
    exact (hSpace u s (a s) (b s)).trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (a - b) s) hK)
  have hwl (u q : ParameterPath Θ →ᵇ ParameterPath Θ) (a : ParameterPath Θ) :
      ‖w (displacementLaw μ₀ u) a - w (displacementLaw μ₀ q) a‖ ≤ Kμ * ‖u - q‖ :=
    (ContinuousMap.norm_le _ (mul_nonneg hKμ (norm_nonneg (u - q)))).mpr
      fun s => hLaw u q s (a s)
  obtain ⟨A, u, hA, hu₀, hu, hJoint, hChar, hUnique⟩ :=
    exists_selfConsistentDisplacement μ₀ w hB hK hKμ hT hwb hws hwl
  let μ (t : ℝ) := displacementLaw μ₀ (u t)
  let Ψ (t : ℝ) (γ : ParameterPath Θ) := γ + u t γ
  refine ⟨μ, Ψ, fun t => z (μ t), fun t => p (μ t), ?_⟩
  exact ⟨fun γ => by simp [Ψ, hu₀], by simp [μ, hu₀], hJoint, fun _ _ => rfl,
    fun t _ => hz (u t), fun t _ => hp (u t), fun t _ => hContinuous (μ t),
    fun t ht γ => hChar t ht γ⟩

end CompositionalNetwork
