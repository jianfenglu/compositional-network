import CompositionalNetwork.CLT.NativeWeightedFiveReadouts

/-! Uniform true time geometry for sampled weighted coefficients. All
quantifiers on original label and the data a.e. laws are explicit. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

/-- A common physical-time constant at every depth. The bound on the
adjoint values belongs to their actual joint data law, not an arbitrary
pointwise uniform assumption on all phase values. -/
theorem exists_nativeWeightedTrainingData
    {T : ℝ} (hT : 0 ≤ T) {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z} {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀] (hMom : InitialPathMoment μ₀)
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (hsol : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (m : PhysicalResponseModel T ρ φ μ₀ μ z p) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ (t u : Icc (0:ℝ) T) (s : Depth),
      (∀ a, ‖m.G t s a-m.G u s a‖ ≤ C* |(t:ℝ)-(u:ℝ)|) ∧
      (∀ᵐ x ∂ρ.map Prod.fst, ‖z t s x-z u s x‖ ≤ C* |(t:ℝ)-(u:ℝ)|) ∧
      (∀ᵐ xy ∂ρ, ‖p t s xy.1 xy.2-p u s xy.1 xy.2‖ ≤ C* |(t:ℝ)-(u:ℝ)| ∧
        ‖p t s xy.1 xy.2‖ ≤ M) := by
  obtain ⟨A,hA,_,hGT⟩ := hsol.sampling_characteristic_moduli hT hρ hReg hMom
    m.G m.characteristic_zero m.characteristic_deriv
  obtain ⟨CZ,CP,M,hCZ,hCP,hM,hDat⟩ := hsol.data_profiles_depth_time_moduli hρ hReg
  let C := A+CZ+CP
  have hCA : A ≤ C := by dsimp [C]; linarith
  have hCZ' : CZ ≤ C := by dsimp [C]; linarith
  have hCP' : CP ≤ C := by dsimp [C]; linarith
  refine ⟨C,M,hA.trans hCA,hM,?_⟩
  intro t u s
  have hTime := hDat t t.property u u.property s s
  refine ⟨?_,?_,?_⟩
  · intro a
    have h := (hGT t t.property u u.property s s).1 a a
    apply h.trans
    simp only [sub_self,abs_zero,add_zero,norm_zero]
    exact mul_le_mul_of_nonneg_right hCA (abs_nonneg _)
  · filter_upwards [hTime.1] with x hx
    apply hx.trans
    simp only [sub_self,abs_zero,add_zero]
    exact mul_le_mul_of_nonneg_right hCZ' (abs_nonneg _)
  · filter_upwards [hTime.2] with xy hx
    refine ⟨hx.1.trans ?_,hx.2⟩
    simp only [sub_self,abs_zero,add_zero]
    exact mul_le_mul_of_nonneg_right hCP' (abs_nonneg _)

end CompositionalNetwork.CLT
