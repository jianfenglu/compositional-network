module

public import CompositionalNetwork.ContinuumRegularity
public import CompositionalNetwork.Continuum
public import CompositionalNetwork.LLN.CoupledAveraging
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-!
# Sampling of the exact averaged state Jacobian

Bochner integration commutes with taking a real Hilbert adjoint and
evaluating at a deterministic vector. Actual depth-path moment control
bounds the change of the sampled Jacobian law; independent resampling
of depth coordinates is neither required nor used here.
-/

namespace CompositionalNetwork

open MeasureTheory Set Filter
open scoped NNReal

variable {Ω E Θ : Type*} [MeasurableSpace Ω]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Exact bounded-operator Bochner averaging in the sampled adjoint
increment. This is algebra over the real Hilbert structure. -/
theorem integral_adjoint_apply (μ : Measure Ω) (J : Ω → (E →L[ℝ] E))
    (hJ : Integrable J μ) (u : E) :
    (∫ ω, (J ω).adjoint u ∂μ) = (∫ ω, J ω ∂μ).adjoint u := by
  let ad : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    { toFun := ContinuousLinearMap.adjoint
      map_add' := map_add _
      map_smul' := fun c A => by simp
      cont := ContinuousLinearMap.adjoint.continuous }
  let S : (E →L[ℝ] E) →L[ℝ] E := (ContinuousLinearMap.apply ℝ E u).comp ad
  exact S.integral_comp_comm hJ

variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
variable [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]
variable [SecondCountableTopology (E →L[ℝ] E)]

omit [CompleteSpace E] in
/-- Same-path second moments give the depth variation of the true
averaged Jacobian at fixed state, with a separate state increment. -/
theorem norm_averagedStateJacobian_sub_le_of_pathMoment
    (μ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ]
    {φ : E → Θ → E} (K : ℝ≥0) (hReg : ContinuumResidualRegularity φ K)
    (r s : Depth) (x y : E) {B : ℝ} (hB : 0 ≤ B)
    (hDist : Integrable (fun γ : ParameterPath Θ => dist (γ r) (γ s)) μ)
    (hDistSq : Integrable (fun γ : ParameterPath Θ => dist (γ r) (γ s) ^ 2) μ)
    (hMoment : (∫ γ : ParameterPath Θ, dist (γ r) (γ s) ^ 2 ∂μ) ≤ B ^ 2) :
    ‖averagedStateJacobian φ μ r x - averagedStateJacobian φ μ s y‖ ≤
      (K : ℝ) * (‖x - y‖ + B) := by
  let J (x : E) := continuumStatePartial φ x
  have hInt (u : Depth) (z : E) : Integrable (fun γ : ParameterPath Θ => J z (γ u)) μ := by
    exact Integrable.of_bound
      (((hReg.statePartial_parameter_lipschitz z).continuous.comp (continuous_eval_const u)).aestronglyMeasurable)
      (K : ℝ) (Eventually.of_forall fun γ => hReg.state_bound z (γ u))
  have hJState (u : Depth) :
      ‖averagedStateJacobian φ μ u x - averagedStateJacobian φ μ u y‖ ≤ (K : ℝ) * ‖x - y‖ := by
    change ‖(∫ γ, J x (γ u) ∂μ) - (∫ γ, J y (γ u) ∂μ)‖ ≤ _
    rw [← integral_sub (hInt u x) (hInt u y)]
    have H : ∀ᵐ γ : ParameterPath Θ ∂μ, ‖J x (γ u) - J y (γ u)‖ ≤ (K : ℝ) * ‖x - y‖ :=
      Eventually.of_forall fun γ => (hReg.statePartial_state_lipschitz (γ u)).norm_sub_le x y
    simpa using norm_integral_le_of_norm_le_const (μ := μ) H
  have hJDepth :
      ‖averagedStateJacobian φ μ r y - averagedStateJacobian φ μ s y‖ ≤ (K : ℝ) * B := by
    rw [averagedStateJacobian_eq_marginal φ μ r y (hReg.statePartial_parameter_lipschitz y).continuous,
      averagedStateJacobian_eq_marginal φ μ s y (hReg.statePartial_parameter_lipschitz y).continuous]
    exact norm_integral_map_sub_le_of_coupled_dist_sq
      (measurable_depthEval r) (measurable_depthEval s)
      (J y) (hReg.statePartial_parameter_lipschitz y).continuous.measurable
      (hInt r y) (hInt s y) K.coe_nonneg hB
      (fun a b => by simpa only [dist_eq_norm, J] using (hReg.statePartial_parameter_lipschitz y).norm_sub_le a b)
      hDist hDistSq hMoment
  calc
    _ ≤ ‖averagedStateJacobian φ μ r x - averagedStateJacobian φ μ r y‖ +
        ‖averagedStateJacobian φ μ r y - averagedStateJacobian φ μ s y‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
      exact dist_triangle _ _ _
    _ ≤ _ := by rw [mul_add]; exact add_le_add (hJState r) hJDepth

end CompositionalNetwork
