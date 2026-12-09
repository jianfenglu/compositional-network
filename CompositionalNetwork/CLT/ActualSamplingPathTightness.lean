import CompositionalNetwork.CLT.ActualJointProfileModuli
import CompositionalNetwork.CLT.InitializedSamplingPathTightness
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! The actual path-space tightness step of Proposition 4.1 for the
forward and adjoint forcing jointly. -/
namespace CompositionalNetwork
open MeasureTheory Set
open scoped ENNReal NNReal

variable {X Z Θ : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]

omit [NormedSpace ℝ X] [InnerProductSpace ℝ Z] [CompleteSpace Z] in
/-- The actual Hilbert target is separable from the data-space premises;
no additional hypothesis on the fluctuation target is needed. -/
theorem samplingProfileSpace_secondCountable (ρ : Measure (X × Z)) [IsProbabilityMeasure ρ] :
    SecondCountableTopology (SamplingProfileSpace ρ) := by
  letI : IsProbabilityMeasure (ρ.map Prod.fst) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  infer_instance

variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable [MeasurableSpace (Z →L[ℝ] Z)] [BorelSpace (Z →L[ℝ] Z)]
  [SecondCountableTopology (Z →L[ℝ] Z)]

/-- The two components are those of (35)–(38) computed with one actual
characteristic. The family consists of the joint native law (39), not
a product of unrelated forward and adjoint paths or a Gaussian proxy. -/
theorem exists_actual_jointSamplingPath_compact_containment
    {T : ℝ} (hT : 0 ≤ T) {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ]
    (hρ : IsCompact ρ.support) {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀] (hMom : InitialPathMoment μ₀)
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p) :
    ∃ (G : ℝ → Depth → Θ → Θ)
      (F : Icc (0:ℝ) T → Depth → Θ → SamplingProfileSpace ρ)
      (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2)),
      (∀ s a, G 0 s a = a) ∧
      (∀ s a t, t ∈ Icc (0:ℝ) T → HasDerivWithinAt (fun u => G u s a)
        (continuumCoordinateVelocity ρ φ (z t) (p t) s (G t s a)) (Icc 0 T) t) ∧
      (∀ t : Icc (0:ℝ) T, ∀ s a, ∃
        (hZ : MemLp (forwardSamplingProfile φ (μ t) (z t) (G t) s a) 2 (ρ.map Prod.fst))
        (hP : MemLp (adjointSamplingProfile φ (μ t) (z t) (p t) (G t) s a) 2 ρ),
        F t s a = jointSamplingProfile ρ φ (μ t) (z t) (p t) (G t) s a hZ hP) ∧
      ∀ η : ℝ, 0 < η → ∃ K : Set C(SamplingSquare,SamplingProfileSpace ρ), IsCompact K ∧
        ∀ L : ℕ+, (@Measure.map _ _ _ (borel _) (initializedSamplingPath hT L F hF)
          (independentInitializationLaw L μ₀)) Kᶜ ≤ ENNReal.ofReal η := by
  letI : MeasurableSpace (SamplingProfileSpace ρ) := borel _
  letI : BorelSpace (SamplingProfileSpace ρ) := ⟨rfl⟩
  letI : SecondCountableTopology (SamplingProfileSpace ρ) := samplingProfileSpace_secondCountable ρ
  obtain ⟨G,F,M,hM,hG0,hGD,hG,hC,hB,hCenter⟩ := exists_actual_jointSamplingProfile hT hρ hReg h
  obtain ⟨C,hC₀,hLip⟩ := actual_jointSamplingProfile_time_depth_label_modulus hT hρ hReg hMom h
    G hG0 hGD F hG
  have hF := continuous_samplingProfile_of_modulus F hC₀ hLip
  exact ⟨G,F,hF,hG0,hGD,hG,fun η hη =>
    initializedSamplingPath_compact_containment hT μ₀ hMom F hF hM hC₀ hB hC hCenter hLip hη⟩

end CompositionalNetwork
