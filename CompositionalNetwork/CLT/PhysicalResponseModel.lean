module

public import CompositionalNetwork.PhysicalStateParameterRelease
public import CompositionalNetwork.CLT.ActualParameterVariation
public import CompositionalNetwork.CLT.ActualParameterForcing
public import CompositionalNetwork.CLT.PointwiseCoefficientRealization

/-! All six literal physical coefficient families of (43)–(47), on one
original trained characteristic, on the full Hilbert coefficient domains. -/

public section
namespace CompositionalNetwork.CLT

open Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

noncomputable abbrev ForwardDataHilbert (ρ : Measure (X × Z)) :=
  Lp Z 2 (ρ.map Prod.fst)

abbrev AdjointDataHilbert (ρ : Measure (X × Z)) := Lp Z 2 ρ

/-- Every coefficient is identified with the manuscript's physical formula;
the separate Hilbert and pointwise representations of M and F are
compatible under the original depth-label law. -/
structure PhysicalResponseModel (T : ℝ) (ρ : Measure (X × Z)) (φ : Z → Θ → Z)
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (μ : ℝ → Measure (ParameterPath Θ))
    (z : ℝ → ℝ → X → Z) (p : ℝ → ℝ → X → Z → Z) where
  G : ℝ → Depth → Θ → Θ
  coeff : CoupledResponseCoefficients T (ForwardDataHilbert ρ) (AdjointDataHilbert ρ)
    (InitialParameterHilbert μ₀)
  point : PointwiseParameterCoefficients (Depth × Θ) Θ coeff
  characteristic_zero : ∀ s a, G 0 s a = a
  characteristic_deriv : ∀ s a t, t ∈ Icc (0 : ℝ) T → HasDerivWithinAt (fun u => G u s a)
    (continuumCoordinateVelocity ρ φ (z t) (p t) s (G t s a)) (Icc 0 T) t
  characteristic_law : ∀ (t : Icc (0 : ℝ) T) s,
    depthMarginal (μ t) s = Measure.map (G t s) (depthMarginal μ₀ s)
  terminal_lift : coeff.J = terminalDataLift ρ
  forward_matrix : ∀ t s (g : ForwardDataHilbert ρ),
    coeff.A t s g =ᵐ[ρ.map Prod.fst] fun x => averagedStateJacobian φ (μ t) s (z t s x) (g x)
  adjoint_matrix : ∀ t s (v : AdjointDataHilbert ρ),
    coeff.Aadj t s v =ᵐ[ρ] fun xy => (averagedStateJacobian φ (μ t) s (z t s xy.1)).adjoint (v xy)
  cross_matrix : ResponsePath T (DepthResponse (ForwardDataHilbert ρ →L[ℝ] AdjointDataHilbert ρ))
  cross_matrix_apply : ∀ t s (g : ForwardDataHilbert ρ), cross_matrix t s g =ᵐ[ρ] fun xy =>
    (depthAverageMatrix (stateStatePartial φ) (μ t) s (z t s xy.1) (g xy.1)).adjoint (p t s xy.1 xy.2)
  cross_integral : ∀ t (g : DepthResponse (ForwardDataHilbert ρ)) (s : Depth),
    coeff.B t g s = ∫ r in (s : ℝ)..1,
      cross_matrix t (continuumTimeClamp zero_le_one r) (g (continuumTimeClamp zero_le_one r))
  forward_parameter_matrix : Icc (0 : ℝ) T → Depth × Θ → Θ →L[ℝ] ForwardDataHilbert ρ
  adjoint_parameter_matrix : Icc (0 : ℝ) T → Depth × Θ → Θ →L[ℝ] AdjointDataHilbert ρ
  forward_parameter_apply : ∀ (t : Icc (0 : ℝ) T) (s : Depth) (a v : Θ),
    forward_parameter_matrix t (s, a) v =ᵐ[ρ.map Prod.fst] fun x =>
      continuumParameterPartial φ (z t s x) (G t s a) v
  adjoint_parameter_apply : ∀ (t : Icc (0 : ℝ) T) (s : Depth) (a v : Θ),
    adjoint_parameter_matrix t (s, a) v =ᵐ[ρ] fun xy =>
      (parameterStatePartial φ (z t s xy.1, G t s a) v).adjoint (p t s xy.1 xy.2)
  forward_parameter_integral : ∀ (t : Icc (0 : ℝ) T) (u : InitialParameterHilbert μ₀) (s : Depth),
    coeff.C t u s = ∫ x in (fun q : Depth × Θ => (q.1 : ℝ)) ⁻¹' Ioc 0 (s : ℝ),
      forward_parameter_matrix t x (u x) ∂initialDepthLabelLaw μ₀
  adjoint_parameter_integral : ∀ (t : Icc (0 : ℝ) T) (u : InitialParameterHilbert μ₀) (s : Depth),
    coeff.D t u s = ∫ x in (fun q : Depth × Θ => (q.1 : ℝ)) ⁻¹' Ioc (s : ℝ) 1,
      adjoint_parameter_matrix t x (u x) ∂initialDepthLabelLaw μ₀
  parameter_class : point.toClass = responseParameterToL2 (initialDepthLabelLaw μ₀)
  parameter_variation : ∀ (t : Icc (0 : ℝ) T) (s : Depth) (a v : Θ),
    point.mt (s, a) t v = -∫ xy, (parameterParameterPartial φ (z t s xy.1, G t s a) v).adjoint
      (p t s xy.1 xy.2) ∂ρ
  parameter_forcing : ∀ (t : Icc (0 : ℝ) T) (s : Depth) (a : Θ)
      (w : ResponseStates (ForwardDataHilbert ρ) (AdjointDataHilbert ρ)),
    point.f t w (s, a) = -((∫ xy, (stateParameterPartial φ (z t s xy.1, G t s a) (w.1 s xy.1)).adjoint
      (p t s xy.1 xy.2) ∂ρ) +
        (∫ xy, (continuumParameterPartial φ (z t s xy.1) (G t s a)).adjoint (w.2 s xy) ∂ρ))

set_option maxHeartbeats 3000000 in
theorem exists_physicalResponseModel
    {T : ℝ} (hT : 0 ≤ T) {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀] (hMom : InitialPathMoment μ₀)
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (K K₃ : ℝ≥0) (hReg : ContinuumResidualRegularity φ K)
    (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (hZZ : ∀ q, ‖stateStatePartial φ q‖ ≤ (K : ℝ))
    (hZΘ : ∀ q, ‖parameterStatePartial φ q‖ ≤ (K : ℝ))
    (hΘΘ : ∀ q, ‖parameterParameterPartial φ q‖ ≤ (K : ℝ)) :
    Nonempty (PhysicalResponseModel T ρ φ μ₀ μ z p) := by
  obtain ⟨G, _, C, JC, hG₀, hG, hLaw, ⟨Bg, Cg, hGS, hGT⟩, hJC, _, _, _, hC⟩ :=
    exists_actual_forwardParameterCoefficient hT hρ h K hReg
  obtain ⟨_, D, JD, hJD, _, _, hD⟩ :=
    exists_actual_adjointParameterCoefficient hρ h K K₃ hReg h₃ hK₃ hZΘ G Bg Cg hGS hGT
  obtain ⟨A, Aadj, _, hA, hAadj, _, _⟩ :=
    exists_actual_stateJacobianCoefficients hT hρ hMom h K hReg G Bg Cg hGS hGT hLaw
  obtain ⟨B, JB, hJB, hB⟩ :=
    exists_actual_stateAdjointCrossCoefficient hT hρ hMom h K K₃ hReg h₃ hK₃ hZZ G Bg Cg hGS hGT hLaw
  obtain ⟨m, Bm, _, Dm, hm, hBm, hmLip, hDm⟩ :=
    exists_actual_parameterVariation hρ h K K₃ hReg h₃ hK₃ hΘΘ G Bg Cg hGS hGT
  obtain ⟨f, Bf, _, Df, hf, hBf, hfLip, hDf⟩ :=
    exists_actual_parameterForcing hρ h K K₃ hReg h₃ hK₃ hZΘ G Bg Cg hGS hGT
  obtain ⟨c, eA, eAadj, eJ, eB, eC, eD, l, eν, em, ef⟩ :=
    exists_pointwiseRealization (initialDepthLabelLaw μ₀)
      (⟨Prod.fst, continuous_fst⟩ : C(Depth × Θ, ResponseDepth)) A Aadj (terminalDataLift ρ) B C D
      m f (fun t => (hmLip t).continuous) (fun t => (hfLip t).continuous)
        Bm Bf Dm Df hBm hBf hDm hDf
  refine ⟨{
    G := G, coeff := c, point := l
    characteristic_zero := hG₀, characteristic_deriv := hG, characteristic_law := hLaw
    terminal_lift := eJ
    forward_matrix := ?_, adjoint_matrix := ?_,
    cross_matrix := JB, cross_matrix_apply := hJB, cross_integral := ?_
    forward_parameter_matrix := JC, adjoint_parameter_matrix := JD
    forward_parameter_apply := hJC, adjoint_parameter_apply := hJD
    forward_parameter_integral := ?_, adjoint_parameter_integral := ?_
    parameter_class := eν, parameter_variation := ?_, parameter_forcing := ?_
  }⟩
  · rw [eA]; exact hA
  · rw [eAadj]; exact hAadj
  · rw [eB]; exact hB
  · rw [eC]; exact hC
  · rw [eD]; exact hD
  · intro t s a v
    rw [em]
    exact hm t s a v
  · intro t s a w
    rw [ef]
    exact hf t s a (w.1 s) (w.2 s)

end CompositionalNetwork.CLT
