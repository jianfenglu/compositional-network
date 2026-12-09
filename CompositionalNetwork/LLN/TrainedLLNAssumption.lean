module

public import CompositionalNetwork.ContinuumWellPosedness
public import CompositionalNetwork.LLN.TrainedCompositionalLLN

/-! # Trained LLN directly under Assumptions 2.2 and 2.3 -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal Topology
namespace CompositionalNetwork

variable {X Θ d : Type*} [Fintype d]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] [ProperSpace Θ]
variable [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable [MeasurableSpace (EuclideanSpace ℝ d)] [BorelSpace (EuclideanSpace ℝ d)]
variable [MeasurableSpace (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)]
variable [BorelSpace (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)]
variable [SecondCountableTopology (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)]

local notation "Z" => EuclideanSpace ℝ d

/-- The actual coupled trained LLN conclusion for the prescribed
continuum profiles, including the terminal network output. -/
abbrev TrainedCompositionalLLNClaim
    (T : ℝ)
    (ρ : Measure (X × Z)) [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    (V : X →L[ℝ] Z) (φ : Z → Θ → Z)
    (hSmooth : ContDiff ℝ 2 (Function.uncurry φ))
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (z : ℝ → ℝ → X → Z) (p : ℝ → ℝ → X → Z → Z) : Prop :=
    let hφ := hSmooth.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)
    let hd := fun a => hφ.differentiable_one.comp
      (differentiable_id.prodMk (differentiable_const (c := a)))
    ∃ (C : ℝ) (G : ℝ → Depth → Θ → Θ) (F : (L : ℕ+) → ℝ → (Fin L → Θ) → (Fin L → Θ)),
      0 ≤ C ∧
      (∀ s a, G 0 s a = a) ∧
      (∀ s a t, t ∈ Icc (0 : ℝ) T → HasDerivWithinAt (fun u => G u s a)
        (continuumCoordinateVelocity ρ φ (z t) (p t) s (G t s a)) (Icc 0 T) t) ∧
      (∀ L a, F L 0 a = a) ∧
      (∀ L a t, t ∈ Icc 0 T → HasDerivWithinAt (fun t => F L t a)
        (layerVelocity ρ hρ L V φ hφ (F L t a)) (Icc 0 T) t) ∧
      ∀ (L : ℕ+) t, t ∈ Icc (0 : ℝ) T →
        let ξ := independentInitializationLaw L μ₀
        (parameterCouplingError ξ L.val
          (fun t j a => F L t a j - auxiliaryTrainingParameters L G t a j) t ≤ C / (L.val : ℝ)) ∧
        (∀ (x : X), x ∈ (ρ.map Prod.fst).support → ∀ i : Fin (L.val + 1),
          (∫ a, ‖forwardState L φ (F L t a) (V x) i -
            forwardState L φ (auxiliaryTrainingParameters L G t a) (V x) i‖ ^ 2 ∂ξ) ≤ C / (L.val : ℝ)) ∧
        (∀ xy : X × Z, xy ∈ ρ.support → ∀ i : Fin (L.val + 1),
          (∫ a, ‖networkAdjoint L φ hd (F L t a) (V xy.1) xy.2 i -
            p t (parameterCouplingDepth L i) xy.1 xy.2‖ ^ 2 ∂ξ) ≤ C / (L.val : ℝ)) ∧
        (∀ (x : X), x ∈ (ρ.map Prod.fst).support → ∀ i : Fin (L.val + 1),
          (∫ a, ‖forwardState L φ (F L t a) (V x) i -
            z t (parameterCouplingDepth L i) x‖ ^ 2 ∂ξ) ≤ C / (L.val : ℝ)) ∧
        (∀ (x : X), x ∈ (ρ.map Prod.fst).support →
          (∫ a, ‖networkOutput L φ (F L t a) (V x) - z t 1 x‖ ^ 2 ∂ξ) ≤ C / (L.val : ℝ))

/-- Proposition 3.3 and Theorem 3.4 from the literal assumptions of the
manuscript. The true self-consistent continuum path law is constructed
here, not assumed supplied by the caller. The finite initialization is
the independently sampled product in Assumption 2.3. -/
theorem trainedCompositionalLLN_of_Assumption22
    {T : ℝ} (hT : 0 ≤ T)
    (ρ : Measure (X × Z)) [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    (V : X →L[ℝ] Z) (φ : Z → Θ → Z)
    {C : ℝ} (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (hZero : ∀ a, φ 0 a = 0)
    (hBound : ∀ z a,
      ‖continuumStatePartial φ z a‖ +
      ‖continuumParameterPartial φ z a‖ +
      ‖fderiv ℝ (fun x => continuumStatePartial φ x a) z‖ +
      ‖fderiv ℝ (continuumStatePartial φ z) a‖ +
      ‖fderiv ℝ (continuumParameterPartial φ z) a‖ ≤ C)
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀] (hMoment : InitialPathMoment μ₀) :
    ∃ μ Ψ z p, FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p ∧
      TrainedCompositionalLLNClaim T ρ hρ V φ hφ μ₀ z p := by
  have hReg := continuumResidualRegularity_of_jointPartialBound hφ hZero hBound
  obtain ⟨μ, Ψ, z, p, hsol⟩ :=
    finite_continuumPathLaw_exists_of_jointPartialBound ρ hρ V φ μ₀ hφ hZero hBound hT
  exact ⟨μ, Ψ, z, p, hsol,
    trainedCompositionalLLN_on_data_support hT hρ (Real.toNNReal C) hReg hMoment hsol (0 : Θ)⟩

end CompositionalNetwork
