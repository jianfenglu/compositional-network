module

public import CompositionalNetwork.CLT.PhysicalResponseModel

/-! Proposition 4.3: actual deterministic linear fluctuation system. -/

public section
namespace CompositionalNetwork.CLT

open Set MeasureTheory
open scoped ENNReal NNReal

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

variable {T : ℝ} {ρ : Measure (X × Z)} {φ : Z → Θ → Z}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}

namespace PhysicalResponseModel

variable (model : PhysicalResponseModel T ρ φ μ₀ μ z p)

noncomputable abbrev PhysicalForcing (T : ℝ) (ρ : Measure (X × Z)) :=
  ResponsePath T (ResponseStates (ForwardDataHilbert ρ) (AdjointDataHilbert ρ))

noncomputable abbrev PhysicalResponse (T : ℝ) (ρ : Measure (X × Z)) (μ₀ : Measure (ParameterPath Θ)) :=
  PhysicalForcing T ρ × ResponsePath T (InitialParameterHilbert μ₀)

/-- The actual bounded jointly continuous (hence Borel measurable)
pointwise representative of Q. -/
noncomputable def responseRepresentative (hT : 0 ≤ T) (w : PhysicalForcing T ρ) :
    ResponsePath T (BoundedContinuousFunction (Depth × Θ) Θ) :=
  model.point.profile hT ((model.coeff.solve hT w).1)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X]
  [BorelSpace Z] [SecondCountableTopology Z] in
theorem responseRepresentative_ae_class
    (hT : 0 ≤ T) (w : PhysicalForcing T ρ) (t : Icc (0 : ℝ) T) :
    (model.coeff.solve hT w).2 t =ᵐ[initialDepthLabelLaw μ₀]
      model.responseRepresentative hT w t := by
  have h := model.point.class_profile_eq hT w t
  rw [model.parameter_class] at h
  rw [← h]
  exact responseParameterToL2_rep _ _

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X]
  [BorelSpace Z] [SecondCountableTopology Z] in
theorem responseRepresentative_continuous_derivative (hT : 0 ≤ T) (w : PhysicalForcing T ρ)
    (x : Depth × Θ) :
    Continuous (fun t : Icc (0 : ℝ) T =>
      model.point.mt x t (model.responseRepresentative hT w t x) +
        model.point.f t ((model.coeff.solve hT w).1 t) x) := by
  let ev : BoundedContinuousFunction (Depth × Θ) Θ →L[ℝ] Θ :=
    BoundedContinuousFunction.evalCLM ℝ x
  have hq : Continuous (fun t => model.responseRepresentative hT w t x) :=
    ev.continuous.comp (model.responseRepresentative hT w).continuous
  have hf : Continuous (fun t : Icc (0 : ℝ) T => model.point.f t ((model.coeff.solve hT w).1 t) x) :=
    ev.continuous.comp (model.point.f.continuous.clm_apply ((model.coeff.solve hT w).1).continuous)
  exact ((model.point.mt x).continuous.clm_apply hq).add hf

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X]
  [BorelSpace Z] [SecondCountableTopology Z] in
theorem responseRepresentative_unique_ivp (hT : 0 ≤ T) (w : PhysicalForcing T ρ)
    (x : Depth × Θ) :
    ∃! q : ResponsePath T Θ, q ⟨0, le_rfl, hT⟩ = 0 ∧
      ∀ t : Icc (0 : ℝ) T, HasDerivWithinAt (fun u => q (continuumTimeClamp hT u))
        (model.point.mt x t (q t) + model.point.f t ((model.coeff.solve hT w).1 t) x) (Icc 0 T) t := by
  let g := (model.coeff.solve hT w).1
  let ev : BoundedContinuousFunction (Depth × Θ) Θ →L[ℝ] Θ :=
    BoundedContinuousFunction.evalCLM ℝ x
  let q : ResponsePath T Θ :=
    ⟨fun t => model.responseRepresentative hT w t x,
      ev.continuous.comp (model.responseRepresentative hT w).continuous⟩
  refine ⟨q, ⟨?_, model.point.profile_hasDerivWithinAt hT g x⟩, ?_⟩
  · change model.point.profile hT g ⟨0, le_rfl, hT⟩ x = 0
    rw [model.point.profile_zero]
    rfl
  · intro r hr
    apply ContinuousMap.ext
    intro t
    exact model.point.pointwise_ivp_eq hT g x r hr.1 hr.2 t

set_option maxHeartbeats 2000000 in
omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X]
  [BorelSpace Z] [SecondCountableTopology Z] in
/-- The zero-depth and terminal adjoint identities for the forcing convention (42). -/
theorem response_boundaries (hT : 0 ≤ T) (w : PhysicalForcing T ρ)
    (h0 : ∀ t, (w t).1 ⟨0, le_rfl, zero_le_one⟩ = 0) (t : Icc (0 : ℝ) T) :
    (((model.coeff.solve hT w).1 t).1 ⟨0, le_rfl, zero_le_one⟩ = 0) ∧
    (((model.coeff.solve hT w).1 t).2 responseDepthOne =
      model.coeff.J (((model.coeff.solve hT w).1 t).1 responseDepthOne)) := by
  have hs := model.coeff.solve_isSolution hT w
  have hz := model.coeff.isSolution_forward_apply hT hs t ⟨0, le_rfl, zero_le_one⟩
  have hp := model.coeff.isSolution_adjoint_apply hT hs t responseDepthOne
  refine ⟨?_, ?_⟩
  · rw [model.forward_parameter_integral, h0] at hz
    simpa only [Ioc_self, preimage_empty, setIntegral_empty, intervalIntegral.integral_same, add_zero] using hz
  · rw [model.cross_integral, model.adjoint_parameter_integral] at hp
    have hone : (responseDepthOne : ℝ) = 1 := rfl
    simpa only [hone, Ioc_self, preimage_empty, setIntegral_empty, intervalIntegral.integral_same,
      sub_self, add_zero] using hp

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X]
  [BorelSpace Z] [SecondCountableTopology Z] in
/-- The deterministic Proposition 4.3 conclusions, all for the exact
coefficient model of (43)–(47). The solution map is itself the bounded
linear map `model.coeff.solve hT`. -/
theorem theorem43_from_actual_coefficients (hT : 0 ≤ T) :
    (∀ w : PhysicalForcing T ρ, ∃! Y : PhysicalResponse T ρ μ₀, model.coeff.IsSolution hT w Y) ∧
    (∀ (w : PhysicalForcing T ρ) t,
      (model.coeff.solve hT w).2 t =ᵐ[initialDepthLabelLaw μ₀] model.responseRepresentative hT w t) ∧
    (∀ w : PhysicalForcing T ρ, Continuous (fun q : Icc (0 : ℝ) T × (Depth × Θ) =>
      model.responseRepresentative hT w q.1 q.2)) ∧
    (∀ (w : PhysicalForcing T ρ) (x : Depth × Θ),
      ∃! q : ResponsePath T Θ, q ⟨0, le_rfl, hT⟩ = 0 ∧
        ∀ t : Icc (0 : ℝ) T, HasDerivWithinAt (fun u => q (continuumTimeClamp hT u))
          (model.point.mt x t (q t) + model.point.f t ((model.coeff.solve hT w).1 t) x) (Icc 0 T) t) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (w : PhysicalForcing T ρ) (t : Icc (0 : ℝ) T) (x : Depth × Θ),
      ‖pathOperator (.const _ (ContinuousLinearMap.fst ℝ (DepthResponse (ForwardDataHilbert ρ))
        (DepthResponse (AdjointDataHilbert ρ)))) ((model.coeff.solve hT w).1)‖ +
      ‖pathOperator (.const _ (ContinuousLinearMap.snd ℝ (DepthResponse (ForwardDataHilbert ρ))
        (DepthResponse (AdjointDataHilbert ρ)))) ((model.coeff.solve hT w).1)‖ +
      ‖model.responseRepresentative hT w t x‖ ≤ C * ‖w‖) := by
  exact ⟨model.coeff.existsUnique_solution hT, model.responseRepresentative_ae_class hT,
    fun w => model.point.continuous_profile_eval hT ((model.coeff.solve hT w).1),
    model.responseRepresentative_unique_ivp hT, model.point.joint_response_bound hT⟩

end PhysicalResponseModel
end CompositionalNetwork.CLT
