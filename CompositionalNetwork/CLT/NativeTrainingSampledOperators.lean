import CompositionalNetwork.CLT.PhysicalResponseCDGeometry
import CompositionalNetwork.CLT.ActualProfileDataModuli
import CompositionalNetwork.CLT.WeightedSampledStateOperators

/-! The five sampled coefficients used in the original C.12 error rows,
with one deterministic bound and the exact physical data actions. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter PhysicalResponseModel
open scoped ENNReal NNReal

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] {φ : Z → Θ → Z}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}

set_option maxSynthPendingDepth 3 in
/-- The actual sampled coefficient row class is not constructed by applying
an arbitrary inverse to the weighted response map. It is an L² multiplier
with the original sampled physical Jacobian on each datum. -/
structure NativeTrainingSampledOperators
    (m : PhysicalResponseModel T ρ φ μ₀ μ z p) (C : ℝ) where
  JA : Icc (0:ℝ) T → Depth → Θ → ForwardDataHilbert ρ →L[ℝ] ForwardDataHilbert ρ
  JH : Icc (0:ℝ) T → Depth → Θ → AdjointDataHilbert ρ →L[ℝ] AdjointDataHilbert ρ
  JB : Icc (0:ℝ) T → Depth → Θ → ForwardDataHilbert ρ →L[ℝ] AdjointDataHilbert ρ
  bound : ∀ t s a, ‖JA t s a‖ ≤ C ∧ ‖m.forward_parameter_matrix t (s,a)‖ ≤ C ∧
    ‖JH t s a‖ ≤ C ∧ ‖JB t s a‖ ≤ C ∧ ‖m.adjoint_parameter_matrix t (s,a)‖ ≤ C
  forward_ae : ∀ t s a u, JA t s a u =ᵐ[ρ.map Prod.fst] fun x =>
    continuumStatePartial φ (z t s x) (m.G t s a) (u x)
  adjoint_ae : ∀ t s a u, JH t s a u =ᵐ[ρ] fun xy =>
    (continuumStatePartial φ (z t s xy.1) (m.G t s a)).adjoint (u xy)
  cross_ae : ∀ t s a u, JB t s a u =ᵐ[ρ] fun xy =>
    (stateStatePartial φ (z t s xy.1,m.G t s a) (u xy.1)).adjoint (p t s xy.1 xy.2)

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 1600000 in
theorem nativeTraining_sampledOperators_exists
    (hT : 0 ≤ T) (hρ : IsCompact ρ.support) {V : X →L[ℝ] Z} (K K₃ : ℝ≥0)
    (hReg : ContinuumResidualRegularity φ K)
    (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (hZZ : ∀ q, ‖stateStatePartial φ q‖ ≤ (K:ℝ))
    (hZΘ : ∀ q, ‖parameterStatePartial φ q‖ ≤ (K:ℝ))
    {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (m : PhysicalResponseModel T ρ φ μ₀ μ z p) :
    ∃ C : ℝ, 1 ≤ C ∧ Nonempty (NativeTrainingSampledOperators m C) := by
  obtain ⟨_,Cg,hGS,_⟩ := m.characteristic_geometry hT hρ h K hReg
  obtain ⟨_,_,M,_,_,hM,hMoment⟩ := h.data_profiles_depth_time_moduli hρ hReg
  obtain ⟨BC,BD,_,_,hC,hD,_,_⟩ := m.exactParameterCD_geometry hT hρ h K hReg K₃ h₃ hK₃ hZΘ
  have hex (t : Icc (0:ℝ) T) (s : Depth) :
      ∃ (JA : Θ → ForwardDataHilbert ρ →L[ℝ] ForwardDataHilbert ρ)
        (JH : Θ → AdjointDataHilbert ρ →L[ℝ] AdjointDataHilbert ρ)
        (JB : Θ → ForwardDataHilbert ρ →L[ℝ] AdjointDataHilbert ρ),
      (∀ a, ‖JA a‖ ≤ (K:ℝ) ∧ ‖JH a‖ ≤ (K:ℝ) ∧ ‖JB a‖ ≤ (K:ℝ)*M) ∧
      (∀ a u, JA a u =ᵐ[ρ.map Prod.fst] fun x =>
        continuumStatePartial φ (z t s x) (m.G t s a) (u x)) ∧
      (∀ a u, JH a u =ᵐ[ρ] fun xy =>
        (continuumStatePartial φ (z t s xy.1) (m.G t s a)).adjoint (u xy)) ∧
      (∀ a u, JB a u =ᵐ[ρ] fun xy =>
        (stateStatePartial φ (z t s xy.1,m.G t s a) (u xy.1)).adjoint (p t s xy.1 xy.2)) := by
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
    obtain ⟨A,H,_,_,hN,hA,hH⟩ := exists_weightedSampledStateMultipliers ρ hReg (z t s) (m.G t s) hz hG
    obtain ⟨B,_,hNB,hB⟩ := exists_weightedSampledStateAdjointCross ρ K K₃ h₃ hK₃ hZZ
      (z t s) (fun xy => p t s xy.1 xy.2) (m.G t s) hz hp hG hM hPB
    exact ⟨A,H,B,fun a => ⟨(hN a).1,(hN a).2,hNB a⟩,hA,hH,hB⟩
  choose JA JH JB hB hA hH hBae using hex
  let C : ℝ := 1+(K:ℝ)+(K:ℝ)*M+BC+BD
  have hK : (K:ℝ) ≤ C := by dsimp [C]; nlinarith [BC.coe_nonneg,BD.coe_nonneg,K.coe_nonneg]
  have hKM : (K:ℝ)*M ≤ C := by dsimp [C]; nlinarith [BC.coe_nonneg,BD.coe_nonneg,K.coe_nonneg]
  have hBC : (BC:ℝ) ≤ C := by dsimp [C]; nlinarith [BD.coe_nonneg,K.coe_nonneg]
  have hBD : (BD:ℝ) ≤ C := by dsimp [C]; nlinarith [BC.coe_nonneg,K.coe_nonneg]
  refine ⟨C,by dsimp [C]; nlinarith [BC.coe_nonneg,BD.coe_nonneg,K.coe_nonneg],
    ⟨{ JA := JA, JH := JH, JB := JB, bound := ?_, forward_ae := hA,
        adjoint_ae := hH, cross_ae := hBae }⟩⟩
  intro t s a
  exact ⟨((hB t s a).1).trans hK,(hC t (s,a)).trans hBC,
    ((hB t s a).2.1).trans hK,((hB t s a).2.2).trans hKM,(hD t (s,a)).trans hBD⟩

end CompositionalNetwork.CLT

