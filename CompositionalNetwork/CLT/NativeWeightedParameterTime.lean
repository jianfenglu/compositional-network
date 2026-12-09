import CompositionalNetwork.CLT.NativeWeightedTrainingData

/-! Time secants of the two sampled parameter coefficients, in the
operator norm appropriate to the original L² data errors. -/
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

omit [NormedAddCommGroup X] [BorelSpace X] [SecondCountableTopology X]
  [BorelSpace Z] [SecondCountableTopology Z] in
theorem nativeWeightedForwardParameterMatrix_time_le
    {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    (m : PhysicalResponseModel T ρ φ μ₀ μ z p)
    (t u : Icc (0:ℝ) T) (s : Depth) (a : Θ) {C : ℝ} (hC : 0 ≤ C)
    (hz : ∀ᵐ x ∂ρ.map Prod.fst, ‖z t s x-z u s x‖ ≤ C*dist t u)
    (hG : ‖m.G t s a-m.G u s a‖ ≤ C*dist t u) :
    ‖m.forward_parameter_matrix t (s,a)-m.forward_parameter_matrix u (s,a)‖
      ≤ 2*(K:ℝ)*C*dist t u := by
  let ρX := ρ.map Prod.fst
  letI : IsProbabilityMeasure ρX := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  let A := m.forward_parameter_matrix t (s,a)
  let B := m.forward_parameter_matrix u (s,a)
  let Kt := 2*(K:ℝ)*C*dist t u
  have hKt : 0 ≤ Kt := by dsimp [Kt]; positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hKt
  intro v
  have hN : ∀ᵐ x ∂ρX, ‖((A-B) v) x‖ ≤ Kt*‖v‖ := by
    filter_upwards [hz,m.forward_parameter_apply t s a v,m.forward_parameter_apply u s a v,
      Lp.coeFn_sub (A v) (B v)] with x hx ht hu hsub
    simp only [ContinuousLinearMap.sub_apply,hsub,Pi.sub_apply,A,B,ht,hu]
    rw [← ContinuousLinearMap.sub_apply]
    apply ((continuumParameterPartial φ (z t s x) (m.G t s a) -
      continuumParameterPartial φ (z u s x) (m.G u s a)).le_opNorm _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have h1 := (hReg.parameterPartial_state_lipschitz (m.G t s a)).norm_sub_le (z t s x) (z u s x)
    have h2 := (hReg.parameterPartial_parameter_lipschitz (z u s x)).norm_sub_le (m.G t s a) (m.G u s a)
    apply (norm_sub_le_norm_sub_add_norm_sub _ (continuumParameterPartial φ (z u s x) (m.G t s a)) _).trans
    apply (add_le_add (h1.trans (mul_le_mul_of_nonneg_left hx K.coe_nonneg))
      (h2.trans (mul_le_mul_of_nonneg_left hG K.coe_nonneg))).trans_eq
    dsimp only [Kt]
    ring
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (mul_nonneg hKt (norm_nonneg v)) hN

set_option maxSynthPendingDepth 3 in
omit [NormedAddCommGroup X] [BorelSpace X] [SecondCountableTopology X]
  [BorelSpace Z] [SecondCountableTopology Z] in
theorem nativeWeightedAdjointParameterMatrix_time_le
    (K K₃ : ℝ≥0) (h₃ : ContDiff ℝ 3 (Function.uncurry φ))
    (hK₃ : JointThirdBound φ K₃) (h₂ : ∀ q, ‖parameterStatePartial φ q‖ ≤ (K:ℝ))
    (m : PhysicalResponseModel T ρ φ μ₀ μ z p)
    {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (t u : Icc (0:ℝ) T) (s : Depth) (a : Θ),
      (∀ᵐ x ∂ρ.map Prod.fst, ‖z t s x-z u s x‖ ≤ C*dist t u) →
      (‖m.G t s a-m.G u s a‖ ≤ C*dist t u) →
      (∀ᵐ xy ∂ρ, ‖p t s xy.1 xy.2-p u s xy.1 xy.2‖ ≤ C*dist t u ∧ ‖p t s xy.1 xy.2‖ ≤ M) →
      ‖m.adjoint_parameter_matrix t (s,a)-m.adjoint_parameter_matrix u (s,a)‖ ≤ B*dist t u := by
  obtain ⟨L,hL⟩ := lipschitz_parameterStatePartial φ K₃ h₃ hK₃
  let Dt := ((K:ℝ)+(L:ℝ)*M)*C
  have hDt : 0 ≤ Dt := by dsimp [Dt]; positivity
  refine ⟨Dt,hDt,?_⟩
  intro t u s a hz hG hp
  let A := m.adjoint_parameter_matrix t (s,a)
  let B₀ := m.adjoint_parameter_matrix u (s,a)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hDt dist_nonneg)
  intro v
  have hK : 0 ≤ (Dt*dist t u)*‖v‖ := by positivity
  have hN : ∀ᵐ xy ∂ρ, ‖((A-B₀) v) xy‖ ≤ (Dt*dist t u)*‖v‖ := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hz,hp,m.adjoint_parameter_apply t s a v,
      m.adjoint_parameter_apply u s a v,Lp.coeFn_sub (A v) (B₀ v)] with xy hZ hP ht hu hh
    let J := parameterStatePartial φ (z t s xy.1,m.G t s a)
    let J' := parameterStatePartial φ (z u s xy.1,m.G u s a)
    let w := p t s xy.1 xy.2
    let w' := p u s xy.1 xy.2
    change ‖((A-B₀) v) xy‖ ≤ _
    simp only [ContinuousLinearMap.sub_apply,hh,Pi.sub_apply,A,B₀,ht,hu]
    change ‖adjointAction J w v-adjointAction J' w' v‖ ≤ _
    rw [← ContinuousLinearMap.sub_apply]
    apply ((adjointAction J w-adjointAction J' w').le_opNorm _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hJ : ‖J-J'‖ ≤ (L:ℝ)*(C*dist t u) := by
      apply (hL.norm_sub_le (z t s xy.1,m.G t s a) (z u s xy.1,m.G u s a)).trans
      simp only [Prod.mk_sub_mk,Prod.norm_def]
      exact mul_le_mul_of_nonneg_left (max_le hZ hG) L.coe_nonneg
    apply (norm_adjointAction_sub_le J J' w w').trans
    apply (add_le_add (mul_le_mul hJ hP.2 (norm_nonneg _) (by positivity))
      (mul_le_mul (h₂ _) hP.1 (norm_nonneg _) K.coe_nonneg)).trans_eq
    dsimp only [Dt]
    ring
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hK hN

end CompositionalNetwork.CLT
