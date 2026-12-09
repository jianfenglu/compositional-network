import CompositionalNetwork.CLT.PhysicalResponseMFGeometry
import CompositionalNetwork.CLT.NativeWeightedAdjointPopulation
import CompositionalNetwork.CLT.ActualProfileDataModuli

/-! Supplying all three coefficient-center equalities from the original
physical data geometry, uniformly over the actual solved responses. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter PhysicalResponseModel
open scoped ENNReal NNReal

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
  [SecondCountableTopology (Z →L[ℝ] Z)]
variable {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] {φ : Z → Θ → Z}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 1300000 in
theorem nativeTraining_allPhysicalCenters
    (hT : 0 ≤ T) (hρ : IsCompact ρ.support) {V : X →L[ℝ] Z} (K K₃ : ℝ≥0)
    (hReg : ContinuumResidualRegularity φ K)
    (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (hZZ : ∀ q, ‖stateStatePartial φ q‖ ≤ (K:ℝ))
    {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (m : PhysicalResponseModel T ρ φ μ₀ μ z p)
    {B : ℝ}
    (S : ∀ (t : Icc (0 : ℝ) T) (s r : Depth), m.NativeWeightedStateReadouts hT t s r B) :
    ∀ (t : Icc (0 : ℝ) T) (s r : Depth) (w : PhysicalForcing T ρ),
      (∫ a, (S t s r).forwardA a w ∂depthMarginal μ₀ s) =
        m.coeff.A t s (m.weightedForwardResponseEval hT t s w) ∧
      (∫ a, (S t s r).adjointA a w ∂depthMarginal μ₀ s) =
        m.coeff.Aadj t s (m.weightedAdjointResponseEval hT t r w) ∧
      (∫ a, (S t s r).adjointB a w ∂depthMarginal μ₀ s) =
        m.cross_matrix t s (m.weightedForwardResponseEval hT t s w) := by
  obtain ⟨_,Cg,hGS,_⟩ := m.characteristic_geometry hT hρ h K hReg
  obtain ⟨_,_,M,_,_,_,hMoment⟩ := h.data_profiles_depth_time_moduli hρ hReg
  intro t s r w
  letI : IsProbabilityMeasure (μ t) := h.isProbabilityMeasure t
  have hz := continuumForward_continuous_data (μ t) K hReg.state_lipschitz hReg.parameter_lipschitz
    hReg.zero (h.forward t t.property) s
  have hp := continuumAdjoint_continuous_data (μ t) K hReg.state_lipschitz hReg.parameter_lipschitz
    hReg.zero hReg.statePartial_state_lipschitz hReg.statePartial_parameter_lipschitz hReg.state_bound
    (h.forward t t.property) (h.adjoint t t.property) (finiteSolution_profile_bounds h K hReg t t.property).2 s
  have hPB : ∀ᵐ xy ∂ρ, ‖p t s xy.1 xy.2‖ ≤ M := (hMoment t t.property t t.property s s).2.mono (fun _ hh => hh.2)
  have hG : Continuous (m.G t s) := by
    apply (show LipschitzWith Cg (m.G t s) from ?_).continuous
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [dist_eq_norm]
    simpa [dist_eq_norm,mul_comm] using hGS t s s a b
  exact ⟨nativeWeightedForwardA_average_eq hReg m hT t s r hz hG (S t s r) w,
    nativeWeightedAdjointA_average_eq hReg m hT t s r hz hG (S t s r) w,
    nativeWeightedAdjointB_average_eq K K₃ h₃ hK₃ hZZ m hT t s r hz hG hp hPB (S t s r) w⟩

end CompositionalNetwork.CLT

