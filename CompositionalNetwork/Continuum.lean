module

public import CompositionalNetwork.Finite
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval
public import Mathlib.Probability.Independence.Basic

/-! # Continuum model and its path-law initialization

Section 2.2, equations (6)–(10), and the initialization in Assumptions
2.2(iii) and 2.3. These are model definitions and elementary law identities.
They do not posit well-posedness or the estimates of Proposition 2.5.
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace CompositionalNetwork

abbrev Depth := unitInterval

/-- Continuous paths in depth, with the sup norm and its Borel sigma algebra. -/
abbrev ParameterPath (Θ : Type*) [TopologicalSpace Θ] := C(Depth, Θ)

noncomputable instance parameterPathMeasurableSpace {Θ : Type*} [TopologicalSpace Θ] :
    MeasurableSpace (ParameterPath Θ) := borel _

instance parameterPathBorelSpace {Θ : Type*} [TopologicalSpace Θ] :
    BorelSpace (ParameterPath Θ) := ⟨rfl⟩

section Marginals
variable {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]

theorem measurable_depthEval (s : Depth) :
    Measurable (fun γ : ParameterPath Θ => γ s) :=
  (continuous_eval_const s).measurable

/-- Evaluation pushforward used in (10) and in the initialization. -/
noncomputable def depthMarginal (μ : Measure (ParameterPath Θ)) (s : Depth) : Measure Θ :=
  μ.map (fun γ => γ s)

instance depthMarginal_probability (μ : Measure (ParameterPath Θ))
    [IsProbabilityMeasure μ] (s : Depth) : IsProbabilityMeasure (depthMarginal μ s) :=
  Measure.isProbabilityMeasure_map (measurable_depthEval s).aemeasurable

/-- Evaluation of an actual random path has the corresponding marginal. -/
theorem depthMarginal_map {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    {γ : Ω → ParameterPath Θ} (hγ : Measurable γ) (s : Depth) :
    depthMarginal (ν.map γ) s = ν.map (fun ω => γ ω s) :=
  Measure.map_map (measurable_depthEval s) hγ

/-- Incoming layer location on the normalized depth mesh. -/
noncomputable def layerDepth (L : ℕ+) (j : Fin L) : Depth :=
  ⟨(j.val : ℝ) / (L.val : ℝ),
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_iff₀ (by exact_mod_cast L.property)).2 (by
      rw [one_mul]
      exact_mod_cast j.isLt.le)⟩

/-- Assumption 2.3 uses a product law, not evaluations of one shared path. -/
noncomputable def independentInitializationLaw (L : ℕ+)
    (μ : Measure (ParameterPath Θ)) : Measure (Fin L → Θ) :=
  Measure.pi (fun j : Fin L => depthMarginal μ (layerDepth L j))

instance independentInitializationLaw_probability (L : ℕ+)
    (μ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (independentInitializationLaw L μ) := by
  unfold independentInitializationLaw
  infer_instance

theorem independentInitializationLaw_map_eval (L : ℕ+)
    (μ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ] (j : Fin L) :
    (independentInitializationLaw L μ).map (fun θ => θ j) =
      depthMarginal μ (layerDepth L j) := by
  unfold independentInitializationLaw
  rw [show (fun θ : Fin L → Θ => θ j) = Function.eval j from rfl, Measure.pi_map_eval]
  simp

theorem independentInitializationLaw_iIndepFun (L : ℕ+)
    (μ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ] :
    iIndepFun (fun (j : Fin L) (θ : Fin L → Θ) => θ j) (independentInitializationLaw L μ) := by
  unfold independentInitializationLaw
  simpa using (iIndepFun_pi
    (μ := fun j : Fin L => depthMarginal μ (layerDepth L j)) (X := fun _ => id)
    (fun _ => measurable_id.aemeasurable))

end Marginals

/-- Assumption 2.2(iii). The nonnegative extended integral prevents a
nonintegrable squared increment from satisfying the estimate by convention. -/
structure InitialPathMoment {Θ : Type*} [NormedAddCommGroup Θ]
    (μ : Measure (ParameterPath Θ)) : Prop where
  secondMomentAtZero :
    (∫⁻ γ, ENNReal.ofReal (‖γ (0 : Depth)‖ ^ 2) ∂μ) < ∞
  increments : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ s r : Depth,
    (∫⁻ γ, ENNReal.ofReal (‖γ s - γ r‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal (C₀ * |(s : ℝ) - (r : ℝ)| ^ 2)

section Equations
variable {X Z Θ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]

/-- The average residual in the forward equation (6). -/
noncomputable def averagedResidual (φ : Z → Θ → Z) (μ : Measure (ParameterPath Θ))
    (s : Depth) (z : Z) : Z :=
  ∫ γ, φ z (γ s) ∂μ

/-- The average of the state derivative in (7), before taking its adjoint. -/
noncomputable def averagedStateJacobian (φ : Z → Θ → Z)
    (μ : Measure (ParameterPath Θ)) (s : Depth) (z : Z) : Z →L[ℝ] Z :=
  ∫ γ, fderiv ℝ (fun w => φ w (γ s)) z ∂μ

/-- State equation (6), including the boundary value at the input. Values
outside the interval do not enter the within-set derivative. -/
def ContinuumForward (V : X →L[ℝ] Z) (φ : Z → Θ → Z)
    (μ : Measure (ParameterPath Θ)) (z : ℝ → X → Z) : Prop :=
  (∀ x, z 0 x = V x) ∧
    ∀ (s : Depth) x, HasDerivWithinAt (fun r => z r x)
      (averagedResidual φ μ s (z s x)) unitInterval s

/-- Backward adjoint equation (7), with the terminal residual. -/
def ContinuumAdjoint (φ : Z → Θ → Z) (μ : Measure (ParameterPath Θ))
    (z : ℝ → X → Z) (p : ℝ → X → Z → Z) : Prop :=
  (∀ x y, p 1 x y = z 1 x - y) ∧
    ∀ (s : Depth) x y, HasDerivWithinAt (fun r => p r x y)
      (-(ContinuousLinearMap.adjoint (averagedStateJacobian φ μ s (z s x)) (p s x y)))
      unitInterval s

/-- The population loss (8) associated to the continuum forward solution. -/
noncomputable def continuumLoss (ρ : Measure (X × Z)) (z : ℝ → X → Z) : ℝ :=
  ∫ xy, sampleLoss (z 1 xy.1) xy.2 ∂ρ

/-- The instantaneous coordinate velocity preceding (9). -/
noncomputable def continuumCoordinateVelocity (ρ : Measure (X × Z)) (φ : Z → Θ → Z)
    (z : ℝ → X → Z) (p : ℝ → X → Z → Z) (s : Depth) (a : Θ) : Θ :=
  -(∫ xy, ContinuousLinearMap.adjoint (fderiv ℝ (φ (z s xy.1)) a)
    (p s xy.1 xy.2) ∂ρ)

/-- Path-law solution of (9). Depth continuity of the velocity path is an
obligation, not an implicit zero fallback. The characteristic equation uses
one common full-measure set of labels for all training times. -/
structure ContinuumPathLawSolution {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (ρ : Measure (X × Z)) (V : X →L[ℝ] Z) (φ : Z → Θ → Z)
    (μ₀ : Measure (ParameterPath Θ)) (μ : ℝ → Measure (ParameterPath Θ))
    (θ : ℝ → Ω → ParameterPath Θ) (z : ℝ → ℝ → X → Z)
    (p : ℝ → ℝ → X → Z → Z) : Prop where
  initial : μ 0 = μ₀
  measurablePath : ∀ t ∈ Ici (0 : ℝ), Measurable (θ t)
  law : ∀ t ∈ Ici (0 : ℝ), μ t = ν.map (θ t)
  forward : ∀ t ∈ Ici (0 : ℝ), ContinuumForward V φ (μ t) (z t)
  adjoint : ∀ t ∈ Ici (0 : ℝ), ContinuumAdjoint φ (μ t) (z t) (p t)
  velocityContinuous : ∀ t ∈ Ici (0 : ℝ), ∀ γ : ParameterPath Θ,
    Continuous (fun s => continuumCoordinateVelocity ρ φ (z t) (p t) s (γ s))
  characteristic : ∀ᵐ ω ∂ν, ∀ (t : ℝ) (ht : t ∈ Ici (0 : ℝ)),
    HasDerivWithinAt (fun u => θ u ω)
      ⟨fun s => continuumCoordinateVelocity ρ φ (z t) (p t) s (θ t ω s),
        velocityContinuous t ht (θ t ω)⟩ (Ici 0) t

variable [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

omit [CompleteSpace Z] [MeasurableSpace Z] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] in
/-- The raw forward drift depends only on the one-depth marginal. -/
theorem averagedResidual_eq_marginal (φ : Z → Θ → Z)
    (μ : Measure (ParameterPath Θ)) (s : Depth) (z : Z) (hφ : Continuous (φ z)) :
    averagedResidual φ μ s z = ∫ a, φ z a ∂depthMarginal μ s := by
  unfold averagedResidual depthMarginal
  exact (integral_map (measurable_depthEval s).aemeasurable hφ.aestronglyMeasurable).symm

omit [CompleteSpace Z] [MeasurableSpace Z] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] in
/-- The same one-depth reduction holds for the averaged state Jacobian. -/
theorem averagedStateJacobian_eq_marginal (φ : Z → Θ → Z)
    (μ : Measure (ParameterPath Θ)) (s : Depth) (z : Z)
    (hφ : Continuous (fun a => fderiv ℝ (fun w => φ w a) z)) :
    averagedStateJacobian φ μ s z =
      ∫ a, fderiv ℝ (fun w => φ w a) z ∂depthMarginal μ s := by
  unfold averagedStateJacobian depthMarginal
  exact (integral_map (measurable_depthEval s).aemeasurable hφ.aestronglyMeasurable).symm

omit [MeasurableSpace X] [CompleteSpace Z] [MeasurableSpace Z]
  [InnerProductSpace ℝ Θ] [CompleteSpace Θ] in
/-- The forward equation is unchanged by replacing a law with any coupling
having the same marginals (Remark 2.1). -/
theorem continuumForward_iff_of_marginals (V : X →L[ℝ] Z) (φ : Z → Θ → Z)
    (μ ν : Measure (ParameterPath Θ)) (h : ∀ s, depthMarginal μ s = depthMarginal ν s)
    (hφ : ∀ z, Continuous (φ z)) (z : ℝ → X → Z) :
    ContinuumForward V φ μ z ↔ ContinuumForward V φ ν z := by
  have hd (s : Depth) (v : Z) : averagedResidual φ μ s v = averagedResidual φ ν s v := by
    rw [averagedResidual_eq_marginal φ μ s v (hφ v),
      averagedResidual_eq_marginal φ ν s v (hφ v), h s]
  simp only [ContinuumForward, hd]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
  [MeasurableSpace Z] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] in
/-- The backward equation is also unchanged by a different coupling of the
same marginals (Remark 2.1). -/
theorem continuumAdjoint_iff_of_marginals (φ : Z → Θ → Z)
    (μ ν : Measure (ParameterPath Θ)) (h : ∀ s, depthMarginal μ s = depthMarginal ν s)
    (hφ : ∀ z, Continuous (fun a => fderiv ℝ (fun w => φ w a) z))
    (z : ℝ → X → Z) (p : ℝ → X → Z → Z) :
    ContinuumAdjoint φ μ z p ↔ ContinuumAdjoint φ ν z p := by
  have hd (s : Depth) (v : Z) :
      averagedStateJacobian φ μ s v = averagedStateJacobian φ ν s v := by
    rw [averagedStateJacobian_eq_marginal φ μ s v (hφ v),
      averagedStateJacobian_eq_marginal φ ν s v (hφ v), h s]
  simp only [ContinuumAdjoint, hd]

omit [SecondCountableTopology Θ] in
/-- Equation (10) for any candidate path-law solution with its actual law. -/
theorem ContinuumPathLawSolution.depthLaw {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {ρ : Measure (X × Z)} {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {μ₀ : Measure (ParameterPath Θ)} {μ : ℝ → Measure (ParameterPath Θ)}
    {θ : ℝ → Ω → ParameterPath Θ} {z : ℝ → ℝ → X → Z}
    {p : ℝ → ℝ → X → Z → Z}
    (h : ContinuumPathLawSolution ν ρ V φ μ₀ μ θ z p) (t : ℝ) (ht : t ∈ Ici 0)
    (s : Depth) : depthMarginal (μ t) s = ν.map (fun ω => θ t ω s) := by
  rw [h.law t ht]
  exact depthMarginal_map ν (h.measurablePath t ht) s

end Equations
end CompositionalNetwork
