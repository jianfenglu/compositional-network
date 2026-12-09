import CompositionalNetwork.CLT.NativeWeightedTrainingData
import CompositionalNetwork.CLT.WeightedLpOperatorTime

/-! Time secants for both native adjoint state rows of (224). The
adjoint response uses the outgoing node r, while adjoint data and the
crossed forward row retain the incoming node s. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter PhysicalResponseModel
open scoped ENNReal NNReal

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] {φ : Z → Θ → Z}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}

set_option maxSynthPendingDepth 3 in
omit [NormedAddCommGroup X] [BorelSpace X] [SecondCountableTopology X]
  [BorelSpace Z] [SecondCountableTopology Z] [IsProbabilityMeasure ρ] in
theorem nativeWeightedAdjointA_time_sub_le
    {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    (m : PhysicalResponseModel T ρ φ μ₀ μ z p)
    (hT : 0 ≤ T) (t u : Icc (0:ℝ) T) (s r : Depth)
    {B : ℝ} (S : m.NativeWeightedStateReadouts hT t s r B)
    (S' : m.NativeWeightedStateReadouts hT u s r B)
    {C : ℝ} (hC : 0 ≤ C)
    (hz : ∀ᵐ x ∂ρ.map Prod.fst, ‖z t s x-z u s x‖ ≤ C*dist t u)
    (hG : ∀ a, ‖m.G t s a-m.G u s a‖ ≤ C*dist t u)
    (a : Θ) (w : PhysicalForcing T ρ) :
    ‖S.adjointA a w-S'.adjointA a w‖ ≤
      (K:ℝ)*‖m.weightedAdjointResponseEval hT t r w-m.weightedAdjointResponseEval hT u r w‖+
      2*(K:ℝ)*C*dist t u*‖m.weightedAdjointResponseEval hT u r w‖ := by
  let J (xy : X × Z) := (continuumStatePartial φ (z t s xy.1) (m.G t s a)).adjoint
  let J' (xy : X × Z) := (continuumStatePartial φ (z u s xy.1) (m.G u s a)).adjoint
  apply norm_lp_operator_apply_sub_le _ _ _ _ J J' (S.adjoint_ae a w) (S'.adjoint_ae a w)
    K.coe_nonneg (by positivity)
  · exact Eventually.of_forall fun xy => by
      simpa only [J,ContinuousLinearMap.adjoint.norm_map] using hReg.state_bound (z t s xy.1) (m.G t s a)
  · filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hz] with xy hZ
    simp only [J,J',← map_sub,ContinuousLinearMap.adjoint.norm_map]
    have h1 := (hReg.statePartial_state_lipschitz (m.G t s a)).norm_sub_le (z t s xy.1) (z u s xy.1)
    have h2 := (hReg.statePartial_parameter_lipschitz (z u s xy.1)).norm_sub_le (m.G t s a) (m.G u s a)
    apply (norm_sub_le_norm_sub_add_norm_sub _ (continuumStatePartial φ (z u s xy.1) (m.G t s a)) _).trans
    exact (add_le_add (h1.trans (mul_le_mul_of_nonneg_left hZ K.coe_nonneg))
      (h2.trans (mul_le_mul_of_nonneg_left (hG a) K.coe_nonneg))).trans_eq (by ring)

set_option maxSynthPendingDepth 3 in
omit [NormedAddCommGroup X] [BorelSpace X] [SecondCountableTopology X]
  [BorelSpace Z] [SecondCountableTopology Z] [IsProbabilityMeasure ρ] in
theorem exists_nativeWeightedAdjointB_time_sub_le
    (K K₃ : ℝ≥0) (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (h₂ : ∀ q, ‖stateStatePartial φ q‖ ≤ (K:ℝ))
    (m : PhysicalResponseModel T ρ φ μ₀ μ z p)
    (hT : 0 ≤ T) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (t u : Icc (0:ℝ) T) (s r : Depth)
      {B : ℝ} (S : m.NativeWeightedStateReadouts hT t s r B)
      (S' : m.NativeWeightedStateReadouts hT u s r B)
      (a : Θ) (w : PhysicalForcing T ρ),
      (∀ᵐ x ∂ρ.map Prod.fst, ‖z t s x-z u s x‖ ≤ C*dist t u) →
      (∀ a, ‖m.G t s a-m.G u s a‖ ≤ C*dist t u) →
      (∀ᵐ xy ∂ρ, ‖p t s xy.1 xy.2-p u s xy.1 xy.2‖ ≤ C*dist t u ∧
        ‖p t s xy.1 xy.2‖ ≤ M ∧ ‖p u s xy.1 xy.2‖ ≤ M) →
      ‖S.adjointB a w-S'.adjointB a w‖ ≤
        (K:ℝ)*M*‖m.weightedForwardResponseEval hT t s w-m.weightedForwardResponseEval hT u s w‖+
        A*dist t u*‖m.weightedForwardResponseEval hT u s w‖ := by
  obtain ⟨L,hL⟩ := lipschitz_stateStatePartial φ K₃ h₃ hK₃
  let D := ((K:ℝ)+(L:ℝ)*M)*C
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro t u s r B S S' a w hz hG hp
  let g := m.weightedForwardResponseEval hT t s w
  let g' := m.weightedForwardResponseEval hT u s w
  let J (xy : X × Z) := stateStatePartial φ (z t s xy.1,m.G t s a)
  let J' (xy : X × Z) := stateStatePartial φ (z u s xy.1,m.G u s a)
  let R (xy : X × Z) := adjointAction (J xy) (p t s xy.1 xy.2)
  let R' (xy : X × Z) := adjointAction (J' xy) (p u s xy.1 xy.2)
  have hF : S.adjointB a w =ᵐ[ρ] fun xy => R xy (terminalDataLift ρ g xy) := by
    filter_upwards [S.cross_ae a w,terminalDataLift_ae_apply ρ g] with xy hx hg
    rw [hx,hg]
    rfl
  have hF' : S'.adjointB a w =ᵐ[ρ] fun xy => R' xy (terminalDataLift ρ g' xy) := by
    filter_upwards [S'.cross_ae a w,terminalDataLift_ae_apply ρ g'] with xy hx hg
    rw [hx,hg]
    rfl
  have hB : ∀ᵐ xy ∂ρ, ‖R xy‖ ≤ (K:ℝ)*M := by
    filter_upwards [hp] with xy hP
    exact (norm_adjointAction_le _ _).trans (mul_le_mul (h₂ _) hP.2.1 (norm_nonneg _) K.coe_nonneg)
  have hΔ : ∀ᵐ xy ∂ρ, ‖R xy-R' xy‖ ≤ D*dist t u := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hz,hp] with xy hZ hP
    have hJ : ‖J xy-J' xy‖ ≤ (L:ℝ)*(C*dist t u) := by
      apply (hL.norm_sub_le (z t s xy.1,m.G t s a) (z u s xy.1,m.G u s a)).trans
      simp only [Prod.mk_sub_mk,Prod.norm_def]
      exact mul_le_mul_of_nonneg_left (max_le hZ (hG a)) L.coe_nonneg
    apply (norm_adjointAction_sub_le (J xy) (J' xy) (p t s xy.1 xy.2) (p u s xy.1 xy.2)).trans
    apply (add_le_add (mul_le_mul hJ hP.2.1 (norm_nonneg _) (by positivity))
      (mul_le_mul (h₂ _) hP.1 (norm_nonneg _) K.coe_nonneg)).trans_eq
    dsimp only [D]
    ring
  have h := norm_lp_operator_apply_sub_le _ _ _ _ R R' hF hF'
    (mul_nonneg K.coe_nonneg hM) (mul_nonneg hD dist_nonneg) hB hΔ
  simpa only [← map_sub,norm_terminalDataLift] using h

end CompositionalNetwork.CLT
