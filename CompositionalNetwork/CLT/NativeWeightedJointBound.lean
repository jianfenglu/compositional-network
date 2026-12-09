import CompositionalNetwork.CLT.ActualWeightedJointSource

/-! A uniform bound for any literal joint profile of the prescribed
actual characteristic, not only the particular constructed version. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory
open scoped ENNReal NNReal

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
  [MeasurableSpace (Z →L[ℝ] Z)] [BorelSpace (Z →L[ℝ] Z)] [SecondCountableTopology (Z →L[ℝ] Z)]

set_option maxSynthPendingDepth 3 in
theorem exists_bound_literalJointSamplingProfile
    {T : ℝ} (hT : 0 ≤ T) {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z} {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀] (hMom : InitialPathMoment μ₀)
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (hsol : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (G : ℝ → Depth → Θ → Θ)
    (hG₀ : ∀ s a, G 0 s a = a)
    (hGD : ∀ s a t, t ∈ Icc (0:ℝ) T → HasDerivWithinAt (fun u => G u s a)
      (continuumCoordinateVelocity ρ φ (z t) (p t) s (G t s a)) (Icc 0 T) t)
    (F : Icc (0:ℝ) T → Depth → Θ → SamplingProfileSpace ρ)
    (hF : ∀ (t : Icc (0:ℝ) T) s a, ∃
      (hZ : MemLp (forwardSamplingProfile φ (μ t) (z t) (G t) s a) 2 (ρ.map Prod.fst))
      (hP : MemLp (adjointSamplingProfile φ (μ t) (z t) (p t) (G t) s a) 2 ρ),
      F t s a = jointSamplingProfile ρ φ (μ t) (z t) (p t) (G t) s a hZ hP) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t s a, ‖F t s a‖ ≤ M := by
  obtain ⟨F₀,M,hM,hF₀,_,hB,_⟩ := exists_centeredJointSamplingProfile_of_actualCharacteristic
    hT hρ hReg hsol G hG₀ hGD hMom
  refine ⟨M,hM,fun t s a => ?_⟩
  have he : F t s a = F₀ t s a := by
    obtain ⟨hZ,hP,hEq⟩ := hF t s a
    obtain ⟨hZ₀,hP₀,hEq₀⟩ := hF₀ t s a
    exact hEq.trans hEq₀.symm
  simpa only [he] using hB t s a

end CompositionalNetwork.CLT
