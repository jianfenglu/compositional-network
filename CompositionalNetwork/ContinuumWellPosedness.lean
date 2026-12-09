module

public import CompositionalNetwork.ContinuumAssembly
public import CompositionalNetwork.ContinuumRegularity
public import CompositionalNetwork.ContinuumProfiles
public import CompositionalNetwork.ContinuumProfileControls

@[expose] public section

/-!
# Finite-horizon existence in Proposition 2.5

The input assumptions here expose the partial regularity of the residual
block. The training velocity, its coupling estimate, and the nonlinear
self-consistency are the original equations of the manuscript.
-/

namespace CompositionalNetwork
open MeasureTheory Set Filter
open scoped NNReal BoundedContinuousFunction

variable {X Z Θ : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
variable [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
variable [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

set_option maxHeartbeats 1000000 in
/-- The original nonlinear continuum path-law evolution exists on any
finite nonnegative time horizon. The actual path velocity is not a
free assumption: it is controlled through the solved profiles. The
initial path law can be unbounded; the existence statement does not
need its moment assumptions. -/
theorem finite_continuumPathLaw_exists
    (ρ : Measure (X × Z)) [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    (V : X →L[ℝ] Z) (φ : Z → Θ → Z)
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (K : ℝ≥0) (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hFs : ∀ u, LipschitzWith K (fun x => φ x u))
    (hFt : ∀ x, LipschitzWith K (φ x)) (hZero : ∀ u, φ 0 u = 0)
    (hJs : ∀ u, LipschitzWith K (fun x => fderiv ℝ (fun w => φ w u) x))
    (hJt : ∀ x, LipschitzWith K (fun u => fderiv ℝ (fun w => φ w u) x))
    (hJbound : ∀ x u, ‖fderiv ℝ (fun w => φ w u) x‖ ≤ (K : ℝ))
    (hPjcont : Continuous (fun a : Z × Θ => fderiv ℝ (φ a.1) a.2))
    (hPjbound : ∀ x u, ‖fderiv ℝ (φ x) u‖ ≤ (K : ℝ))
    (hPjs : ∀ u, LipschitzWith K (fun x => fderiv ℝ (φ x) u))
    (hPjt : ∀ x, LipschitzWith K (fun u => fderiv ℝ (φ x) u))
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ μ Ψ z p, FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p := by
  obtain ⟨ME, hEnvelope⟩ := exists_fixedProfile_common_adjoint_envelope ρ hρ V K
  let M : ℝ := (ME : ℝ)
  have hM : 0 ≤ M := ME.coe_nonneg
  let Cq := (K : ℝ) * Real.exp (K + 1)
  let Cp := (Cq + (K : ℝ) * (Cq + 1) * M) * Real.exp (K + 1)
  let KL := (K : ℝ) * (Cp + Cq * M)
  have hKL : 0 ≤ KL := by dsimp only [KL, Cp, Cq]; positivity
  have hPjLip (x y : Z) (a b : Θ) : ‖fderiv ℝ (φ x) a - fderiv ℝ (φ y) b‖ ≤
      (K : ℝ) * (‖x - y‖ + ‖a - b‖) := by
    calc
      _ ≤ ‖fderiv ℝ (φ x) a - fderiv ℝ (φ y) a‖ +
          ‖fderiv ℝ (φ y) a - fderiv ℝ (φ y) b‖ := by
        simp only [← dist_eq_norm]
        exact dist_triangle _ _ _
      _ ≤ (K : ℝ) * ‖x - y‖ + (K : ℝ) * ‖a - b‖ :=
        add_le_add ((hPjs a).norm_sub_le x y) ((hPjt y).norm_sub_le a b)
      _ = _ := by rw [mul_add]
  obtain ⟨z, p, hProfile, hOff⟩ := continuumProfiles_exists V φ hφ K hJbound hZero
  have hCtrl (μ : Measure (ParameterPath Θ)) (hμ : IsProbabilityMeasure μ) := by
    letI : IsProbabilityMeasure μ := hμ
    obtain ⟨hz, hp, hzB, hpB⟩ := hProfile μ hμ
    exact continuumVelocity_profile_controls μ φ K hFs hFt hZero hJs hJt hJbound
      hPjcont hPjbound hPjLip hz hp hpB (hEnvelope _ _ hzB hpB)
  have hAllCont (μ : Measure (ParameterPath Θ)) (γ : ParameterPath Θ) :
      Continuous (fun s => continuumCoordinateVelocity ρ φ (z μ) (p μ) s (γ s)) := by
    classical
    by_cases hμ : IsProbabilityMeasure μ
    · exact (hCtrl μ hμ).2.1 γ
    · have hOff' := hOff μ hμ
      simpa only [hOff', Pi.zero_apply, continuumCoordinateVelocity,
        map_zero, integral_zero, neg_zero] using
        (continuous_const : Continuous (fun _ : Depth => (0 : Θ)))
  let a (u : ParameterPath Θ →ᵇ ParameterPath Θ) (γ : ParameterPath Θ) := γ + u γ
  have hLaw (u v : ParameterPath Θ →ᵇ ParameterPath Θ) (s : Depth) (w : Θ) :
      ‖continuumCoordinateVelocity ρ φ (z (displacementLaw μ₀ u)) (p (displacementLaw μ₀ u)) s w -
        continuumCoordinateVelocity ρ φ (z (displacementLaw μ₀ v)) (p (displacementLaw μ₀ v)) s w‖ ≤
          KL * ‖u - v‖ := by
    have hδ (r : Depth) : ∀ᵐ γ ∂μ₀, ‖a u γ r - a v γ r‖ ≤ ‖u - v‖ := by
      exact Eventually.of_forall fun γ => by
        simp only [a, ContinuousMap.add_apply]
        rw [show γ r + u γ r - (γ r + v γ r) = u γ r - v γ r by abel]
        exact (ContinuousMap.norm_coe_le_norm (u γ - v γ) r).trans
          (BoundedContinuousFunction.norm_coe_le_norm (u - v) γ)
    let μu := displacementLaw μ₀ u
    let μv := displacementLaw μ₀ v
    obtain ⟨hZu, hPu, hZub, hPub⟩ := hProfile μu inferInstance
    obtain ⟨hZv, hPv, hZvb, hPvb⟩ := hProfile μv inferInstance
    have hM₁ : ∀ᵐ xy : X × Z ∂ρ, ∀ s : Depth, ‖p μu s xy.1 xy.2‖ ≤ M :=
      hEnvelope _ _ hZub hPub
    have hM₂ : ∀ᵐ xy : X × Z ∂ρ, ∀ s : Depth, ‖p μv s xy.1 xy.2‖ ≤ M :=
      hEnvelope _ _ hZvb hPvb
    exact continuumCoordinateVelocity_coupled_stability ρ μ₀ (a u) (a v)
      (continuous_displacedLabel u).measurable (continuous_displacedLabel v).measurable
      K hFs hFt hZero hJs hJt hJbound hPjs hPjbound (norm_nonneg (u - v)) hM hδ
      hZu hZv hPu hPv hPub hPvb hM₁ hM₂ s w
  have hKM : 0 ≤ (K : ℝ) * M := mul_nonneg K.coe_nonneg hM
  exact exists_finiteContinuumPathLawSolution_of_profiles ρ V φ μ₀ z p hT hKM hKM hKL
    (fun u => (hProfile (displacementLaw μ₀ u) inferInstance).1)
    (fun u => (hProfile (displacementLaw μ₀ u) inferInstance).2.1)
    hAllCont (fun u => (hCtrl (displacementLaw μ₀ u) inferInstance).2.2.1)
    (fun u => (hCtrl (displacementLaw μ₀ u) inferInstance).2.2.2) hLaw

/-- Finite-horizon existence with the manuscript's stated C² and
partial-derivative bounds, on the original compact data support and
with no support restriction on the initialization law. -/
theorem finite_continuumPathLaw_exists_of_partialBounds
    (ρ : Measure (X × Z)) [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    (V : X →L[ℝ] Z) (φ : Z → Θ → Z)
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (K : ℝ≥0) (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (hZero : ∀ a, φ 0 a = 0)
    (hZ : ∀ z a, ‖continuumStatePartial φ z a‖ ≤ (K : ℝ))
    (hΘ : ∀ z a, ‖continuumParameterPartial φ z a‖ ≤ (K : ℝ))
    (hZZ : ∀ z a, ‖fderiv ℝ (fun x => continuumStatePartial φ x a) z‖ ≤ (K : ℝ))
    (hZΘ : ∀ z a, ‖fderiv ℝ (continuumStatePartial φ z) a‖ ≤ (K : ℝ))
    (hΘΘ : ∀ z a, ‖fderiv ℝ (continuumParameterPartial φ z) a‖ ≤ (K : ℝ))
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ μ Ψ z p, FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p := by
  have h := continuumResidualRegularity_of_partialBounds K hφ hZero hZ hΘ hZZ hZΘ hΘΘ
  exact finite_continuumPathLaw_exists ρ hρ V φ μ₀ K (h.smooth.of_le (by decide))
    h.state_lipschitz h.parameter_lipschitz h.zero h.statePartial_state_lipschitz
    h.statePartial_parameter_lipschitz h.state_bound h.parameterPartial_continuous
    h.parameter_bound h.parameterPartial_state_lipschitz h.parameterPartial_parameter_lipschitz hT

/-- The finite-horizon existence portion of Proposition 2.5, with
the single summed derivative hypothesis literally as in Assumption
2.2(ii). The path moments of Assumption 2.2(iii) are not needed yet. -/
theorem finite_continuumPathLaw_exists_of_jointPartialBound
    (ρ : Measure (X × Z)) [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    (V : X →L[ℝ] Z) (φ : Z → Θ → Z)
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    {C : ℝ} (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (hZero : ∀ a, φ 0 a = 0)
    (hB : ∀ z a,
      ‖continuumStatePartial φ z a‖ +
      ‖continuumParameterPartial φ z a‖ +
      ‖fderiv ℝ (fun x => continuumStatePartial φ x a) z‖ +
      ‖fderiv ℝ (continuumStatePartial φ z) a‖ +
      ‖fderiv ℝ (continuumParameterPartial φ z) a‖ ≤ C)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ μ Ψ z p, FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p := by
  have h := continuumResidualRegularity_of_jointPartialBound hφ hZero hB
  exact finite_continuumPathLaw_exists ρ hρ V φ μ₀ (Real.toNNReal C)
    (h.smooth.of_le (by decide)) h.state_lipschitz h.parameter_lipschitz h.zero
    h.statePartial_state_lipschitz h.statePartial_parameter_lipschitz h.state_bound
    h.parameterPartial_continuous h.parameter_bound h.parameterPartial_state_lipschitz
    h.parameterPartial_parameter_lipschitz hT

end CompositionalNetwork
