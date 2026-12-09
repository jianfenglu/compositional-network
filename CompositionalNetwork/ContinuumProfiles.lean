module

public import CompositionalNetwork.FixedProfile
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section

/-!
# Uniform fixed-profile selection and the compact data envelope

Choose the unique-in-depth fixed-law profiles once for each probability
law. Outside the probability domain they are explicitly zero; actual
displacement laws are always probabilities, so the fallback is never
used by the nonlinear dynamics.
-/

namespace CompositionalNetwork
open MeasureTheory Set Filter
open scoped NNReal

variable {X Z Θ : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
variable [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

omit [CompleteSpace Θ] in
/-- Deterministic choice of the exact fixed-law forward and adjoint
solutions for every probability input, including both pointwise
exponential bounds. -/
theorem continuumProfiles_exists
    (V : X →L[ℝ] Z) (φ : Z → Θ → Z)
    (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (K : ℝ≥0) (hJ : ∀ x u, ‖fderiv ℝ (fun w => φ w u) x‖ ≤ (K : ℝ))
    (hZero : ∀ u, φ 0 u = 0) :
    ∃ (z : Measure (ParameterPath Θ) → ℝ → X → Z)
      (p : Measure (ParameterPath Θ) → ℝ → X → Z → Z),
      (∀ μ : Measure (ParameterPath Θ), IsProbabilityMeasure μ →
        ContinuumForward V φ μ (z μ) ∧ ContinuumAdjoint φ μ (z μ) (p μ) ∧
        (∀ (s : Depth) x, ‖z μ s x‖ ≤ ‖V x‖ * Real.exp ((K : ℝ) * s)) ∧
        (∀ (s : Depth) x y, ‖p μ s x y‖ ≤ ‖z μ 1 x - y‖ * Real.exp ((K : ℝ) * (1 - s)))) ∧
      (∀ μ : Measure (ParameterPath Θ), ¬ IsProbabilityMeasure μ → p μ = 0) := by
  classical
  have hSol (μ : Measure (ParameterPath Θ)) :
      ∃ (z : ℝ → X → Z) (p : ℝ → X → Z → Z),
      (IsProbabilityMeasure μ →
        ContinuumForward V φ μ z ∧ ContinuumAdjoint φ μ z p ∧
        (∀ (s : Depth) x, ‖z s x‖ ≤ ‖V x‖ * Real.exp ((K : ℝ) * s)) ∧
        (∀ (s : Depth) x y, ‖p s x y‖ ≤ ‖z 1 x - y‖ * Real.exp ((K : ℝ) * (1 - s)))) ∧
      (¬ IsProbabilityMeasure μ → p = 0) := by
    by_cases hμ : IsProbabilityMeasure μ
    · letI : IsProbabilityMeasure μ := hμ
      obtain ⟨z, hz, hzB, _⟩ := fixedProfile_forward_exists_unique φ hφ μ K hJ hZero V
      obtain ⟨p, hp, hpB, _⟩ := fixedProfile_adjoint_exists_unique φ hφ μ K hJ hz
      exact ⟨z, p, fun _ => ⟨hz, hp, hzB, hpB⟩, fun h => (h hμ).elim⟩
    · exact ⟨0, 0, fun h => (hμ h).elim, fun _ => rfl⟩
  choose z p h using hSol
  exact ⟨z, p, fun μ => (h μ).1, fun μ => (h μ).2⟩

variable [MeasurableSpace X] [SecondCountableTopology X]
variable [MeasurableSpace Z] [SecondCountableTopology Z]

omit [CompleteSpace Z] in
/-- The exact data bounds needed by the velocity are a consequence of
compact support, not compact support of the parameter law. -/
theorem ae_dataBounds_of_compact_support {ρ : Measure (X × Z)}
    (V : X →L[ℝ] Z) (hρ : IsCompact ρ.support) :
    ∃ R S : ℝ, 0 ≤ R ∧ 0 ≤ S ∧
      ∀ᵐ xy : X × Z ∂ρ, ‖V xy.1‖ ≤ R ∧ ‖xy.2‖ ≤ S := by
  obtain ⟨R, hR⟩ := hρ.bddAbove_image ((V.continuous.comp continuous_fst).norm.continuousOn)
  obtain ⟨S, hS⟩ := hρ.bddAbove_image (continuous_snd.norm.continuousOn)
  refine ⟨max 0 R, max 0 S, le_max_left _ _, le_max_left _ _, ?_⟩
  filter_upwards [ρ.support_mem_ae] with xy hxy
  exact ⟨(hR ⟨xy, hxy, rfl⟩).trans (le_max_right _ _),
    (hS ⟨xy, hxy, rfl⟩).trans (le_max_right _ _)⟩

end CompositionalNetwork
