module

public import CompositionalNetwork.ContinuumAEUniqueness
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section

/-! Path-norm `C¹` regularity for the actual continuum characteristics. -/

namespace CompositionalNetwork

open Set Filter MeasureTheory
open scoped NNReal Topology

variable {X Z Θ : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
variable [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
variable [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

/-- The derivative of each genuine characteristic is Lipschitz in the full
continuous-depth path norm, with one constant for all initial labels. -/
theorem FiniteContinuumPathLawSolution.exists_lipschitz_characteristic_derivative
    {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (K : ℝ≥0) (hReg : ContinuumResidualRegularity φ K) :
    ∃ C : ℝ≥0, ∃ derivative : ℝ → ParameterPath Θ → ParameterPath Θ,
      (∀ t ∈ Icc (0 : ℝ) T, ∀ γ,
        HasDerivWithinAt (fun u => Ψ u γ) (derivative t γ) (Icc 0 T) t) ∧
      (∀ γ, LipschitzOnWith C (fun t => derivative t γ) (Icc (0 : ℝ) T)) := by
  classical
  obtain ⟨ME, hEnvelope⟩ := exists_fixedProfile_common_adjoint_envelope ρ hρ V K
  let M : ℝ := ME
  let Cq := (K : ℝ) * Real.exp (K + 1)
  let Cp := (Cq + (K : ℝ) * (Cq + 1) * M) * Real.exp (K + 1)
  let B := (K : ℝ) * M
  let L := (K : ℝ) * (Cp + Cq * M)
  have hM : 0 ≤ M := ME.coe_nonneg
  have hB : 0 ≤ B := mul_nonneg K.coe_nonneg hM
  have hL : 0 ≤ L := by dsimp [L, Cp, Cq]; positivity
  let derivative (t : ℝ) (γ : ParameterPath Θ) : ParameterPath Θ :=
    if ht : t ∈ Icc (0 : ℝ) T then
      ⟨fun s => continuumCoordinateVelocity ρ φ (z t) (p t) s (Ψ t γ s),
        h.velocityContinuous t ht (Ψ t γ)⟩
    else 0
  have evalD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (γ : ParameterPath Θ) (s : Depth) :
      derivative t γ s = continuumCoordinateVelocity ρ φ (z t) (p t) s (Ψ t γ s) := by
    simp only [derivative, dif_pos ht]
    rfl
  have hD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (γ : ParameterPath Θ) :
      HasDerivWithinAt (fun u => Ψ u γ) (derivative t γ) (Icc 0 T) t := by
    simpa only [derivative, dif_pos ht] using h.characteristic t ht γ
  have hControl (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) := by
    letI : IsProbabilityMeasure (μ t) := h.isProbabilityMeasure ⟨t, ht⟩
    obtain ⟨hZ, hP⟩ := finiteSolution_profile_bounds h K hReg t ht
    exact continuumVelocity_profile_controls (ρ := ρ) (μ t) φ K hReg.state_lipschitz
      hReg.parameter_lipschitz hReg.zero hReg.statePartial_state_lipschitz
      hReg.statePartial_parameter_lipschitz hReg.state_bound hReg.parameterPartial_continuous
      hReg.parameter_bound hReg.norm_parameterPartial_sub_le
      (h.forward t ht) (h.adjoint t ht) hP (hEnvelope _ _ hZ hP)
  have hAbs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (γ : ParameterPath Θ) :
      ‖derivative t γ‖ ≤ B := by
    apply (ContinuousMap.norm_le _ hB).mpr
    intro s
    rw [evalD t ht γ s]
    exact (hControl t ht).2.2.1 _ _
  have hOrdered (t u : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (hu : u ∈ Icc (0 : ℝ) T)
      (htu : t ≤ u) (γ : ParameterPath Θ) : ‖Ψ u γ - Ψ t γ‖ ≤ B * (u - t) := by
    have hsub : Icc t u ⊆ Icc (0 : ℝ) T := fun r hr => ⟨ht.1.trans hr.1, hr.2.trans hu.2⟩
    exact norm_image_sub_le_of_norm_deriv_le_segment'
      (fun r hr => (hD r (hsub hr) γ).mono hsub)
      (fun r hr => hAbs r (hsub (Ico_subset_Icc_self hr)) γ) u ⟨htu, le_rfl⟩
  have hLabel (t u : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (hu : u ∈ Icc (0 : ℝ) T)
      (γ : ParameterPath Θ) : ‖Ψ t γ - Ψ u γ‖ ≤ B * |t - u| := by
    rcases le_total t u with htu | hut
    · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr htu), neg_sub]
      exact hOrdered t u ht hu htu γ
    · rw [abs_of_nonneg (sub_nonneg.mpr hut)]
      exact hOrdered u t hu ht hut γ
  refine ⟨⟨(B + L) * B, mul_nonneg (add_nonneg hB hL) hB⟩, derivative, hD, ?_⟩
  intro γ
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht u hu
  simp only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_mk]
  let δ := B * |t - u|
  have hδ : 0 ≤ δ := mul_nonneg hB (abs_nonneg _)
  have hδp (r : Depth) : ∀ᵐ γ ∂μ₀, ‖Ψ t γ r - Ψ u γ r‖ ≤ δ :=
    Eventually.of_forall fun γ =>
      (ContinuousMap.norm_coe_le_norm (Ψ t γ - Ψ u γ) r).trans (hLabel t u ht hu γ)
  obtain ⟨hZt, hPt⟩ := finiteSolution_profile_bounds h K hReg t ht
  obtain ⟨hZu, hPu⟩ := finiteSolution_profile_bounds h K hReg u hu
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro s
  have hSame (b : Θ) : ‖continuumCoordinateVelocity ρ φ (z t) (p t) s b -
      continuumCoordinateVelocity ρ φ (z u) (p u) s b‖ ≤ L * δ := by
    exact continuumCoordinateVelocity_coupled_stability ρ μ₀ (Ψ t) (Ψ u)
      (h.continuous_label ⟨t, ht⟩).measurable (h.continuous_label ⟨u, hu⟩).measurable
      K hReg.state_lipschitz hReg.parameter_lipschitz hReg.zero
      hReg.statePartial_state_lipschitz hReg.statePartial_parameter_lipschitz hReg.state_bound
      hReg.parameterPartial_state_lipschitz hReg.parameter_bound hδ hM hδp
      ((h.law t ht) ▸ h.forward t ht) ((h.law u hu) ▸ h.forward u hu)
      ((h.law t ht) ▸ h.adjoint t ht) ((h.law u hu) ▸ h.adjoint u hu)
      hPt hPu (hEnvelope _ _ hZt hPt) (hEnvelope _ _ hZu hPu) s b
  change ‖derivative t γ s - derivative u γ s‖ ≤ _
  rw [evalD t ht γ s, evalD u hu γ s]
  calc
    _ ≤ ‖continuumCoordinateVelocity ρ φ (z t) (p t) s (Ψ t γ s) -
        continuumCoordinateVelocity ρ φ (z t) (p t) s (Ψ u γ s)‖ +
        ‖continuumCoordinateVelocity ρ φ (z t) (p t) s (Ψ u γ s) -
        continuumCoordinateVelocity ρ φ (z u) (p u) s (Ψ u γ s)‖ := by
          simp only [← dist_eq_norm]
          exact dist_triangle _ _ _
    _ ≤ B * δ + L * δ := add_le_add
      (((hControl t ht).2.2.2 _ _ _).trans (mul_le_mul_of_nonneg_left
        ((ContinuousMap.norm_coe_le_norm (Ψ t γ - Ψ u γ) s).trans (hLabel t u ht hu γ)) hB))
      (hSame _)
    _ = _ := by dsimp [δ]; ring

/-- The canonical label trajectories are literally (C^1) on the closed
training-time interval in the continuous-depth path norm. -/
theorem FiniteContinuumPathLawSolution.characteristic_contDiffOn
    {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (K : ℝ≥0) (hReg : ContinuumResidualRegularity φ K) (γ : ParameterPath Θ) :
    ContDiffOn ℝ 1 (fun t => Ψ t γ) (Icc (0 : ℝ) T) := by
  obtain ⟨_, derivative, hD, hLip⟩ :=
    h.exists_lipschitz_characteristic_derivative hρ K hReg
  let convert : ParameterPath Θ →L[ℝ] (ℝ →L[ℝ] ParameterPath Θ) :=
    ContinuousLinearMap.smulRightL ℝ ℝ (ParameterPath Θ) (ContinuousLinearMap.id ℝ ℝ)
  apply (contDiffOn_succ_iff_hasFDerivWithinAt (n := 0) (by simp)).2
  intro x hx
  refine ⟨Icc 0 T, ?_, ?_, fun t => convert (derivative t γ), ?_, ?_⟩
  · rw [insert_eq_of_mem hx]
    exact self_mem_nhdsWithin
  · simp
  · intro t ht
    convert (hD t ht γ).hasFDerivWithinAt using 1
  · rw [contDiffOn_zero]
    exact convert.continuous.comp_continuousOn (hLip γ).continuousOn

variable {Ω : Type*} [MeasurableSpace Ω]

/-- On the same all-time full-measure set supplied by uniqueness, any
native candidate path belongs to the (C^1) class of the revised statement. -/
theorem finite_continuumPathLaw_contDiffOn_ae
    (ρ : Measure (X × Z)) [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {T : ℝ} (hT : 0 ≤ T)
    {μ₁ μ₂ : ℝ → Measure (ParameterPath Θ)}
    {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ} {θ : ℝ → Ω → ParameterPath Θ}
    {z₁ z₂ : ℝ → ℝ → X → Z} {p₁ p₂ : ℝ → ℝ → X → Z → Z}
    (h₁ : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ₁ Ψ z₁ p₁)
    (h₂ : FiniteAEContinuumPathLawSolution T ν ρ V φ μ₀ μ₂ θ z₂ p₂)
    (K : ℝ≥0) (hReg : ContinuumResidualRegularity φ K) :
    ∀ᵐ ω ∂ν, ContDiffOn ℝ 1 (fun t => θ t ω) (Icc (0 : ℝ) T) := by
  filter_upwards [(finite_continuumPathLaw_unique_ae ρ hρ ν hT h₁ h₂ K hReg).1] with ω hω
  exact (h₁.characteristic_contDiffOn hρ K hReg (θ 0 ω)).congr fun t ht => (hω t ht).symm

end CompositionalNetwork
