import CompositionalNetwork.ContinuumActualCharacteristic
import CompositionalNetwork.LLN.AdjointAverage
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Joint continuum sampling profiles of §4.1

The two profiles use the same characteristic and initial label. The
joint data space uses the sum inner product, not the product max norm.
-/

namespace CompositionalNetwork
open MeasureTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace

section Definitions
variable {X Z Θ : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
variable [NormedAddCommGroup Θ]

/-- Equation (35) represented as an actual function of input data. -/
noncomputable def forwardSamplingProfile (φ : Z → Θ → Z)
    (μ : Measure (ParameterPath Θ)) (z : ℝ → X → Z)
    (G : Depth → Θ → Θ) (s : Depth) (a : Θ) (x : X) : Z :=
  φ (z s x) (G s a) - averagedResidual φ μ s (z s x)

/-- Equation (36), including the transpose and the same characteristic
as in (35); the averaged operator is exactly (37). -/
noncomputable def adjointSamplingProfile (φ : Z → Θ → Z)
    (μ : Measure (ParameterPath Θ)) (z : ℝ → X → Z) (p : ℝ → X → Z → Z)
    (G : Depth → Θ → Θ) (s : Depth) (a : Θ) (xy : X × Z) : Z :=
  (continuumStatePartial φ (z s xy.1) (G s a) -
    averagedStateJacobian φ μ s (z s xy.1)).adjoint (p s xy.1 xy.2)

/-- The literal Hilbert sum in (38): the forward data marginal and the full
adjoint data law carry distinct measures. -/
abbrev SamplingProfileSpace (ρ : Measure (X × Z)) :=
  WithLp 2 (Lp Z 2 (ρ.map Prod.fst) × Lp Z 2 ρ)

/-- Bundle the raw data fields into the Hilbert sum. Proof arguments carry
the actual square integrability; there is no fallback profile. -/
noncomputable def jointSamplingProfile (ρ : Measure (X × Z))
    (φ : Z → Θ → Z) (μ : Measure (ParameterPath Θ))
    (z : ℝ → X → Z) (p : ℝ → X → Z → Z)
    (G : Depth → Θ → Θ) (s : Depth) (a : Θ)
    (hZ : MemLp (forwardSamplingProfile φ μ z G s a) 2 (ρ.map Prod.fst))
    (hP : MemLp (adjointSamplingProfile φ μ z p G s a) 2 ρ) : SamplingProfileSpace ρ :=
  WithLp.toLp 2 (hZ.toLp _, hP.toLp _)

end Definitions

section Centering
variable {X Z Θ : Type*}
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
variable [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
variable [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable [MeasurableSpace (Z →L[ℝ] Z)] [BorelSpace (Z →L[ℝ] Z)]
variable [SecondCountableTopology (Z →L[ℝ] Z)]

omit [MeasurableSpace (Z →L[ℝ] Z)] [BorelSpace (Z →L[ℝ] Z)]
  [SecondCountableTopology (Z →L[ℝ] Z)] in
/-- The true one-depth pushforward (12) centers the forward profile for
each data point; boundedness follows from the residual's zero at state 0. -/
theorem integral_forwardSamplingProfile_eq_zero
    {φ : Z → Θ → Z} {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    (μ₀ μ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (G : Depth → Θ → Θ) (s : Depth) (hG : Measurable (G s))
    (hLaw : depthMarginal μ s = (depthMarginal μ₀ s).map (G s))
    (z : ℝ → X → Z) (x : X) :
    (∫ a, forwardSamplingProfile φ μ z G s a x ∂depthMarginal μ₀ s) = 0 := by
  let v := z s x
  let f : Θ → Z := φ v
  have hf : Continuous f := (hReg.parameter_lipschitz v).continuous
  have hb (a : Θ) : ‖f a‖ ≤ (K : ℝ) * ‖v‖ := by
    simpa only [f, hReg.zero a, sub_zero, norm_zero] using
      (hReg.state_lipschitz a).norm_sub_le v 0
  have hInt : Integrable (fun a => f (G s a)) (depthMarginal μ₀ s) :=
    Integrable.of_bound (hf.measurable.comp hG).aestronglyMeasurable _ (Eventually.of_forall fun a => hb _)
  have H : averagedResidual φ μ s v = ∫ a, f (G s a) ∂depthMarginal μ₀ s := by
    rw [averagedResidual_eq_marginal φ μ s v hf, hLaw]
    exact integral_map hG.aemeasurable hf.aestronglyMeasurable
  change (∫ a, f (G s a) - averagedResidual φ μ s v ∂depthMarginal μ₀ s) = 0
  rw [integral_sub hInt (integrable_const _), integral_const]
  simp [H]

omit [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
/-- The same actual pushforward centers the adjoint profile. The
differentiated coefficient is averaged as a bounded operator and its
evaluation at the deterministic data adjoint commutes with the integral. -/
theorem integral_adjointSamplingProfile_eq_zero
    {φ : Z → Θ → Z} {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    (μ₀ μ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (G : Depth → Θ → Θ) (s : Depth) (hG : Measurable (G s))
    (hLaw : depthMarginal μ s = (depthMarginal μ₀ s).map (G s))
    (z : ℝ → X → Z) (p : ℝ → X → Z → Z) (xy : X × Z) :
    (∫ a, adjointSamplingProfile φ μ z p G s a xy ∂depthMarginal μ₀ s) = 0 := by
  let v := z s xy.1
  let w := p s xy.1 xy.2
  let J : Θ → (Z →L[ℝ] Z) := continuumStatePartial φ v
  have hJ : Continuous J := (hReg.statePartial_parameter_lipschitz v).continuous
  have hInt : Integrable (fun a => J (G s a)) (depthMarginal μ₀ s) :=
    Integrable.of_bound (hJ.measurable.comp hG).aestronglyMeasurable _
      (Eventually.of_forall fun a => hReg.state_bound v (G s a))
  have H : averagedStateJacobian φ μ s v = ∫ a, J (G s a) ∂depthMarginal μ₀ s := by
    rw [averagedStateJacobian_eq_marginal φ μ s v hJ, hLaw]
    exact integral_map hG.aemeasurable hJ.aestronglyMeasurable
  change (∫ a, (J (G s a) - averagedStateJacobian φ μ s v).adjoint w ∂depthMarginal μ₀ s) = 0
  rw [integral_adjoint_apply]
  · rw [integral_sub hInt (integrable_const _), integral_const]
    simp [H]
  · exact hInt.sub (integrable_const _)

end Centering

end CompositionalNetwork
