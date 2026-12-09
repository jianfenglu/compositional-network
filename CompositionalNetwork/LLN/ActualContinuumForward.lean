module

public import CompositionalNetwork.ContinuumActualCharacteristic
public import CompositionalNetwork.ContinuumFiniteMoment
public import CompositionalNetwork.LLN.ContinuumForward

@[expose] public section

/-!
# Lemma 3.1 for the original exact continuum characteristic

The characteristic maps and propagated same-path moments in the
fixed-time Euler/centering proof are now supplied by the actual finite
continuum solution; no independent law or moment assumptions remain.
-/

namespace CompositionalNetwork
open MeasureTheory Set
open scoped NNReal

variable {X Θ d : Type*} [Fintype d]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
variable [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable [MeasurableSpace (EuclideanSpace ℝ d)] [BorelSpace (EuclideanSpace ℝ d)]

local notation "Z" => EuclideanSpace ℝ d

/-- Actual auxiliary forward LLN with one constant in layer count,
training time, and all inputs with bounded projected norm. The
expectation remains inside each time/layer/input quantifier. -/
theorem auxiliaryForward_LLN_of_actual_continuum
    {T : ℝ} (hT : 0 ≤ T)
    {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z} (K : ℝ≥0) (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀] (hMoment : InitialPathMoment μ₀)
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p) (a₀ : Θ)
    {R : ℝ} :
    ∃ (G : ℝ → Depth → Θ → Θ) (C : ℝ), 0 ≤ C ∧
      (∀ s a, G 0 s a = a) ∧
      (∀ s a t, t ∈ Icc (0 : ℝ) T → HasDerivWithinAt (fun u => G u s a)
        (continuumCoordinateVelocity ρ φ (z t) (p t) s (G t s a)) (Icc 0 T) t) ∧
      (∀ (t : ℝ) (_ : t ∈ Icc (0 : ℝ) T) (x : X), ‖V x‖ ≤ R →
        ∀ (L : ℕ+) (j : Fin (L.val + 1)),
          (∫ θ, ‖forwardState L φ (fun i => G t (layerDepth L i) (θ i)) (V x) j -
            z t (llnDepthGrid L j) x‖ ^ 2 ∂(independentInitializationLaw L μ₀)) ≤ C / (L.val : ℝ)) := by
  obtain ⟨_, _, G, _, _, hG0, hGD, _, _, hGC, hGLaw⟩ :=
    h.actual_coordinateCharacteristic hT hρ K hReg
  obtain ⟨B, hB, hMom⟩ := h.depthMoment_of_regularResidual hT hρ hMoment K hReg
  let M := Real.exp (K : ℝ) * R
  let C := (3 * ((K : ℝ) * M) ^ 2 +
    4 * ((K : ℝ) * ((K : ℝ) * M) + ((K : ℝ) * Real.sqrt B) * M) ^ 2) *
    Real.exp (2 * (K : ℝ) + 3 * (K : ℝ) ^ 2 + 1)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have h1 : ContDiff ℝ 1 (Function.uncurry φ) := hReg.smooth.of_le (by decide)
  have hState (a : Θ) : Differentiable ℝ (fun u => φ u a) :=
    h1.differentiable_one.comp (differentiable_id.prodMk (differentiable_const (c := a)))
  have hPar (x : Z) : Differentiable ℝ (φ x) :=
    h1.differentiable_one.comp ((differentiable_const (c := x)).prodMk differentiable_id)
  have hField : ContDiff ℝ 2 (Function.uncurry (fun (q : Z × Θ) (a : Θ) => φ q.1 a)) :=
    hReg.smooth.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have hJ : ContDiff ℝ 1 (fun q : Z × Θ => fderiv ℝ (φ q.1) q.2) :=
    hField.fderiv (n := 1) (m := 2) (g := Prod.snd) contDiff_snd (by decide)
  have hMixed (a : Θ) : Differentiable ℝ (fun x => fderiv ℝ (φ x) a) :=
    hJ.differentiable_one.comp (differentiable_id.prodMk (differentiable_const (c := a)))
  have hMB (x : Z) (a : Θ) : ‖fderiv ℝ (fun u => fderiv ℝ (φ u) a) x‖ ≤ (K : ℝ) :=
    norm_fderiv_le_of_lipschitz ℝ (hReg.parameterPartial_state_lipschitz a)
  refine ⟨G, C, hC, hG0, hGD, ?_⟩
  intro t ht x hx L j
  letI : IsProbabilityMeasure (μ t) := h.isProbabilityMeasure ⟨t, ht⟩
  have hGM (s : Depth) : Measurable (G t s) := by
    let e : Θ → Icc (0 : ℝ) T × Depth × Θ := fun a => (⟨t, ht⟩, s, a)
    have he : Continuous e := continuous_const.prodMk (continuous_const.prodMk continuous_id)
    have H := (hGC.comp he).measurable
    simpa only [e, Function.comp_apply] using H
  have hLaw (s : Depth) : Measure.map (G t s) (depthMarginal μ₀ s) = depthMarginal (μ t) s :=
    (hGLaw t ht s).symm
  have H := auxiliaryForward_secondMoment_le_of_continuumForward L V h1.continuous.measurable
    μ₀ (μ t) (G t) hGM hLaw a₀ (z t) (h.forward t ht) x K.coe_nonneg K.coe_nonneg
    (Real.sqrt_nonneg B) hReg.zero hState hReg.state_bound hPar hMixed hMB
    (fun r s => depthMoment_bochner_of_lintegral r s hB (hMom t ht r s)) j
  refine H.trans ?_
  have hM : Real.exp (K : ℝ) * ‖V x‖ ≤ M := mul_le_mul_of_nonneg_left hx (Real.exp_nonneg _)
  dsimp only [C]
  gcongr

/-- Lemma 3.1 with the actual support of the data's first marginal.
The constant is uniform in time, all indices (both endpoints), and all
inputs in that support, with expectation inside these quantifiers. -/
theorem auxiliaryForward_LLN_on_data_support
    {T : ℝ} (hT : 0 ≤ T)
    {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z} (K : ℝ≥0) (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀] (hMoment : InitialPathMoment μ₀)
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p) (a₀ : Θ) :
    ∃ (G : ℝ → Depth → Θ → Θ) (C : ℝ), 0 ≤ C ∧
      (∀ s a, G 0 s a = a) ∧
      (∀ s a t, t ∈ Icc (0 : ℝ) T → HasDerivWithinAt (fun u => G u s a)
        (continuumCoordinateVelocity ρ φ (z t) (p t) s (G t s a)) (Icc 0 T) t) ∧
      (∀ (t : ℝ) (_ : t ∈ Icc (0 : ℝ) T) (x : X), x ∈ (ρ.map Prod.fst).support →
        ∀ (L : ℕ+) (j : Fin (L.val + 1)),
          (∫ θ, ‖forwardState L φ (fun i => G t (layerDepth L i) (θ i)) (V x) j -
            z t (llnDepthGrid L j) x‖ ^ 2 ∂(independentInitializationLaw L μ₀)) ≤ C / (L.val : ℝ)) := by
  let A : Set X := Prod.fst '' ρ.support
  have hA : IsCompact A := hρ.image continuous_fst
  have hNull : ρ.map Prod.fst Aᶜ = 0 := by
    rw [Measure.map_apply measurable_fst hA.isClosed.measurableSet.compl]
    exact measure_mono_null (fun xy hxy hmem => hxy ⟨xy, hmem, rfl⟩) ρ.measure_compl_support
  have hSupp : (ρ.map Prod.fst).support ⊆ A :=
    Measure.support_subset_of_isClosed hA.isClosed hNull
  obtain ⟨R, hR⟩ := hA.bddAbove_image V.continuous.norm.continuousOn
  obtain ⟨G, C, hC, hG0, hGD, hbound⟩ :=
    auxiliaryForward_LLN_of_actual_continuum hT hρ K hReg hMoment h a₀ (R := R)
  exact ⟨G, C, hC, hG0, hGD, fun t ht x hx L j => hbound t ht x
    (hR ⟨x, hSupp hx, rfl⟩) L j⟩

end CompositionalNetwork
