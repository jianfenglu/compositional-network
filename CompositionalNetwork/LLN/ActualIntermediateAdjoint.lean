module

public import CompositionalNetwork.LLN.ContinuumIntermediateAdjoint
public import CompositionalNetwork.ContinuumActualCharacteristic
public import CompositionalNetwork.ContinuumFiniteMoment

@[expose] public section

/-! # Equation (28) for the original actual finite continuum solution -/

namespace CompositionalNetwork
open MeasureTheory Set Filter
open scoped NNReal

variable {X Θ d : Type*} [Fintype d]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
variable [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable [MeasurableSpace (EuclideanSpace ℝ d)] [BorelSpace (EuclideanSpace ℝ d)]
variable [MeasurableSpace (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)]
variable [BorelSpace (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)]
variable [SecondCountableTopology (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)]

local notation "Z" => EuclideanSpace ℝ d

set_option maxHeartbeats 1000000 in
/-- First half of Lemma 3.2, before the deterministic transfer from the
intermediate adjoint to the ordinary auxiliary adjoint. The exact sample
law is the independent product of initial marginals transformed by the
actual coordinate characteristic. -/
theorem intermediateAdjoint_LLN_on_data_support
    {T : ℝ} (hT : 0 ≤ T)
    {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z} (K : ℝ≥0) (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀] (hMoment : InitialPathMoment μ₀)
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p) :
    ∃ (G : ℝ → Depth → Θ → Θ) (C : ℝ), 0 ≤ C ∧
      (∀ s a, G 0 s a = a) ∧
      (∀ s a t, t ∈ Icc (0 : ℝ) T → HasDerivWithinAt (fun u => G u s a)
        (continuumCoordinateVelocity ρ φ (z t) (p t) s (G t s a)) (Icc 0 T) t) ∧
      (∀ (t : ℝ) (_ : t ∈ Icc (0 : ℝ) T) (xy : X × Z), xy ∈ ρ.support →
        ∀ (L : ℕ+) (j : Fin (L.val + 1)),
          (∫ θ, ‖backwardState L
            (fun i => continuumStatePartial φ (z t (layerDepth L i) xy.1)
              (G t (layerDepth L i) (θ i)))
            (z t 1 xy.1 - xy.2) j - p t (llnDepthGrid L j) xy.1 xy.2‖ ^ 2
            ∂(independentInitializationLaw L μ₀)) ≤ C / (L.val : ℝ)) := by
  obtain ⟨_, _, G, _, _, hG0, hGD, _, _, hGC, hGLaw⟩ :=
    h.actual_coordinateCharacteristic hT hρ K hReg
  obtain ⟨B, hB, hMom⟩ := h.depthMoment_of_regularResidual hT hρ hMoment K hReg
  obtain ⟨R, hR⟩ := hρ.bddAbove_image ((V.continuous.comp continuous_fst).norm.continuousOn)
  let R₀ : ℝ := max 0 R
  obtain ⟨M₀, hEnv⟩ := exists_fixedProfile_common_adjoint_envelope ρ hρ V K
  let M : ℝ := M₀
  let k : ℝ := K
  let D := k * (k * (Real.exp k * R₀) + Real.sqrt B)
  let C := (3 * (k * M) ^ 2 + 4 * (2 * k * (k * M) + D * M) ^ 2) *
    Real.exp (2 * k + 3 * k ^ 2 + 1)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨G, C, hC, hG0, hGD, ?_⟩
  intro t ht xy hxy L j
  letI : IsProbabilityMeasure (μ t) := h.isProbabilityMeasure ⟨t, ht⟩
  have hx : ‖V xy.1‖ ≤ R₀ := (hR ⟨xy, hxy, rfl⟩).trans (le_max_right _ _)
  obtain ⟨hzB, hpB⟩ := finiteSolution_profile_bounds h K hReg t ht
  have hpM (s : Depth) : ‖p t s xy.1 xy.2‖ ≤ M := by
    exact norm_le_on_support_of_ae ρ
      (continuumAdjoint_continuous_data (μ t) K hReg.state_lipschitz hReg.parameter_lipschitz
        hReg.zero hReg.statePartial_state_lipschitz hReg.statePartial_parameter_lipschitz
        hReg.state_bound (h.forward t ht) (h.adjoint t ht) hpB s)
      ((hEnv _ _ hzB hpB).mono (fun _ h => h s)) xy hxy
  have hGM (s : Depth) : Measurable (G t s) := by
    let e : Θ → Icc (0 : ℝ) T × Depth × Θ := fun a => (⟨t, ht⟩, s, a)
    have he : Continuous e := continuous_const.prodMk (continuous_const.prodMk continuous_id)
    have H := (hGC.comp he).measurable
    simpa only [e, Function.comp_apply] using H
  have H := intermediateAdjoint_secondMoment_le_of_continuumAdjoint L V K hReg μ₀ (μ t)
    (G t) hGM (fun s => (hGLaw t ht s).symm) (h.forward t ht) (h.adjoint t ht)
    xy.1 xy.2 (Real.sqrt_nonneg B) M₀.coe_nonneg hpM
    (fun r s => depthMoment_bochner_of_lintegral r s hB (hMom t ht r s)) j
  refine H.trans ?_
  have hMz : Real.exp (K : ℝ) * ‖V xy.1‖ ≤ Real.exp (K : ℝ) * R₀ :=
    mul_le_mul_of_nonneg_left hx (Real.exp_nonneg _)
  dsimp only [C, D, k]
  gcongr

end CompositionalNetwork
