module

public import CompositionalNetwork.CLT.ActualForwardParameter
public import CompositionalNetwork.CLT.ActualAdjointParameter

/-! The exact C/D pair uses a single nonlinear trained characteristic and
the original initial depth-label probability law. -/

public section
namespace CompositionalNetwork.CLT

open Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

set_option maxHeartbeats 1000000 in
/-- Simultaneous original (44) coefficients, with prefix and suffix depth
integrals for all L² equivalence classes and quantitative continuity in training time. -/
theorem exists_actual_parameterCoefficients
    {T : ℝ} (hT : 0 ≤ T) {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (K K₃ : ℝ≥0) (hReg : ContinuumResidualRegularity φ K)
    (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (hMixed : ∀ v, ‖parameterStatePartial φ v‖ ≤ (K : ℝ)) :
    ∃ (G : ℝ → Depth → Θ → Θ) (BC BD : ℝ≥0)
      (C : ResponsePath T (InitialParameterHilbert μ₀ →L[ℝ] DepthResponse (Lp Z 2 (ρ.map Prod.fst))))
      (D : ResponsePath T (InitialParameterHilbert μ₀ →L[ℝ] DepthResponse (Lp Z 2 ρ)))
      (JC : Icc (0 : ℝ) T → Depth × Θ → Θ →L[ℝ] Lp Z 2 (ρ.map Prod.fst))
      (JD : Icc (0 : ℝ) T → Depth × Θ → Θ →L[ℝ] Lp Z 2 ρ),
      (∀ s a, G 0 s a = a) ∧
      (∀ s a t, t ∈ Icc (0 : ℝ) T → HasDerivWithinAt (fun u => G u s a)
        (continuumCoordinateVelocity ρ φ (z t) (p t) s (G t s a)) (Icc 0 T) t) ∧
      (∀ t : Icc (0 : ℝ) T, ∀ s, depthMarginal (μ t) s = Measure.map (G t s) (depthMarginal μ₀ s)) ∧
      (∀ t s a v, JC t (s,a) v =ᵐ[ρ.map Prod.fst] fun x =>
        continuumParameterPartial φ (z t s x) (G t s a) v) ∧
      (∀ t s a v, JD t (s,a) v =ᵐ[ρ] fun xy =>
        (parameterStatePartial φ (z t s xy.1, G t s a) v).adjoint (p t s xy.1 xy.2)) ∧
      (∀ t, Continuous (JC t)) ∧ (∀ t, Continuous (JD t)) ∧
      LipschitzWith BC C ∧ LipschitzWith BD D ∧
      (∀ (t : Icc (0 : ℝ) T) (u : InitialParameterHilbert μ₀) (s : Depth),
        C t u s = ∫ x in (fun q : Depth × Θ => (q.1 : ℝ)) ⁻¹' Ioc 0 (s : ℝ),
          JC t x (u x) ∂initialDepthLabelLaw μ₀) ∧
      (∀ (t : Icc (0 : ℝ) T) (u : InitialParameterHilbert μ₀) (s : Depth),
        D t u s = ∫ x in (fun q : Depth × Θ => (q.1 : ℝ)) ⁻¹' Ioc (s : ℝ) 1,
          JD t x (u x) ∂initialDepthLabelLaw μ₀) := by
  obtain ⟨G, BC, C, JC, hG₀, hG, hLaw, ⟨Bg, Cg, hGS, hGT⟩, hJC, hJCC, _, hC, hCeq⟩ :=
    exists_actual_forwardParameterCoefficient hT hρ h K hReg
  obtain ⟨BD, D, JD, hJD, hJDC, hD, hDeq⟩ :=
    exists_actual_adjointParameterCoefficient hρ h K K₃ hReg h₃ hK₃ hMixed G Bg Cg hGS hGT
  exact ⟨G, BC, BD, C, D, JC, JD, hG₀, hG, hLaw, hJC, hJD, hJCC, hJDC, hC, hD, hCeq, hDeq⟩

end CompositionalNetwork.CLT
