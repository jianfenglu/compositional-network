import CompositionalNetwork.CLT.ActualProfileDataModuli
import CompositionalNetwork.ContinuumTimeEstimates

/-! Pointwise support version of the actual continuum profile moduli.
No countable reduction of time or depth and no uniform exceptional-set
hypothesis is needed. -/
namespace CompositionalNetwork
open Set MeasureTheory
open scoped NNReal

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

set_option maxHeartbeats 800000 in
/-- The checked actual profile moduli with the same constants upgraded
to every point of the two original data supports. -/
theorem FiniteContinuumPathLawSolution.data_profiles_depth_time_moduli_on_support
    {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z} {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p) :
    ∃ CZ CP M : ℝ, 0 ≤ CZ ∧ 0 ≤ CP ∧ 0 ≤ M ∧
      ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, ∀ s r : Depth,
        (∀ x ∈ (ρ.map Prod.fst).support,
          ‖z t s x - z t' r x‖ ≤ CZ * (|t-t'| + |(s:ℝ)-(r:ℝ)|)) ∧
        (∀ xy ∈ ρ.support,
          ‖p t s xy.1 xy.2 - p t' r xy.1 xy.2‖ ≤ CP * (|t-t'| + |(s:ℝ)-(r:ℝ)|) ∧
          ‖p t s xy.1 xy.2‖ ≤ M) := by
  obtain ⟨CZ,CP,M,hCZ,hCP,hM,hMod⟩ := h.data_profiles_depth_time_moduli hρ hReg
  have hCont (t : ℝ) (ht : t ∈ Icc 0 T) (s : Depth) :
      Continuous (fun x : X => z t s x) ∧
        Continuous (fun xy : X × Z => p t s xy.1 xy.2) := by
    letI : IsProbabilityMeasure (μ t) := h.isProbabilityMeasure ⟨t,ht⟩
    obtain ⟨_,hPb⟩ := finiteSolution_profile_bounds h K hReg t ht
    exact ⟨continuumForward_continuous_data (μ t) K hReg.state_lipschitz
      hReg.parameter_lipschitz hReg.zero (h.forward t ht) s,
      continuumAdjoint_continuous_data (μ t) K hReg.state_lipschitz
        hReg.parameter_lipschitz hReg.zero hReg.statePartial_state_lipschitz
        hReg.statePartial_parameter_lipschitz hReg.state_bound
        (h.forward t ht) (h.adjoint t ht) hPb s⟩
  refine ⟨CZ,CP,M,hCZ,hCP,hM,?_⟩
  intro t ht t' ht' s r
  obtain ⟨hz,hp⟩ := hMod t ht t' ht' s r
  obtain ⟨hz₁,hp₁⟩ := hCont t ht s
  obtain ⟨hz₂,hp₂⟩ := hCont t' ht' r
  refine ⟨norm_le_on_support_of_ae (ρ.map Prod.fst) (hz₁.sub hz₂) hz,?_⟩
  intro xy hxy
  exact ⟨norm_le_on_support_of_ae ρ (hp₁.sub hp₂) (hp.mono fun _ hv => hv.1) xy hxy,
    norm_le_on_support_of_ae ρ hp₁ (hp.mono fun _ hv => hv.2) xy hxy⟩

/-- The pointwise support statements literally in Proposition 2.5
(17)–(18), with a single common constant before time, depths and data. -/
theorem FiniteContinuumPathLawSolution.depth_profile_estimates_on_support
    {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z} {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ s r : Depth,
      (∀ x ∈ (ρ.map Prod.fst).support,
        ‖z t s x - z t r x‖ ≤ C * |(s:ℝ)-(r:ℝ)|) ∧
      (∀ xy ∈ ρ.support,
        ‖p t s xy.1 xy.2 - p t r xy.1 xy.2‖ ≤ C * |(s:ℝ)-(r:ℝ)|) := by
  obtain ⟨CZ,CP,_,hCZ,_,_,hMod⟩ := h.data_profiles_depth_time_moduli_on_support hρ hReg
  refine ⟨max CZ CP,hCZ.trans (le_max_left _ _),?_⟩
  intro t ht s r
  obtain ⟨hz,hp⟩ := hMod t ht t ht s r
  constructor
  · intro x hx
    refine (show ‖z t s x-z t r x‖ ≤ CZ * |(s:ℝ)-(r:ℝ)| from ?_).trans ?_
    · simpa only [sub_self,abs_zero,zero_add] using hz x hx
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  · intro xy hxy
    refine (show ‖p t s xy.1 xy.2-p t r xy.1 xy.2‖ ≤ CP * |(s:ℝ)-(r:ℝ)| from ?_).trans ?_
    · simpa only [sub_self,abs_zero,zero_add] using (hp xy hxy).1
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

end CompositionalNetwork
