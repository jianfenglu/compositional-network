import CompositionalNetwork.CLT.PhysicalResponseMFGeometry
import CompositionalNetwork.CLT.AdjointAction
import CompositionalNetwork.CLT.DataDuality

/-! Actual averaged state and state-to-adjoint matrix depth geometry:
the other three C.11 Riemann integrands. -/
namespace CompositionalNetwork.CLT
open MeasureTheory Filter Set
open scoped ENNReal NNReal

private theorem norm_Lp_operator_le_of_ae_apply
    {Y E F : Type*} [MeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ν : Measure Y}
    (A : Lp E 2 ν →L[ℝ] Lp F 2 ν) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u, ∀ᵐ x ∂ν, ‖A u x‖ ≤ B*‖u x‖) : ‖A‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro u
  exact Lp.norm_le_mul_norm_of_ae_le_mul (h u)

private theorem norm_Lp_operator_sub_le_of_ae_sub
    {Y E F : Type*} [MeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ν : Measure Y}
    (A B : Lp E 2 ν →L[ℝ] Lp F 2 ν) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u, ∀ᵐ x ∂ν, ‖A u x-B u x‖ ≤ C*‖u x‖) : ‖A-B‖ ≤ C := by
  apply norm_Lp_operator_le_of_ae_apply _ hC
  intro u
  filter_upwards [h u, Lp.coeFn_sub (A u) (B u)] with x hx he
  simpa only [ContinuousLinearMap.sub_apply, he, Pi.sub_apply] using hx

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable {T : ℝ} (hT : 0 ≤ T) {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ]
  (hρ : IsCompact ρ.support) {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
  (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
  (K : ℝ≥0) (hReg : ContinuumResidualRegularity φ K)
  (m : PhysicalResponseModel T ρ φ μ₀ μ z p)

set_option maxHeartbeats 1800000 in
include hT hρ h hReg in
/-- The exact A and Aᵗ of the actual solved model satisfy the uniform
operator and depth-difference bounds, not merely time continuity. -/
theorem PhysicalResponseModel.exactStateAA_geometry (hmom : InitialPathMoment μ₀) :
    ∃ C : ℝ≥0,
      (∀ t s, ‖m.coeff.A t s‖ ≤ (K : ℝ)) ∧
      (∀ t s, ‖m.coeff.Aadj t s‖ ≤ (K : ℝ)) ∧
      (∀ t r s, ‖m.coeff.A t r - m.coeff.A t s‖ ≤ (C : ℝ)*|(r : ℝ)-(s : ℝ)|) ∧
      (∀ t r s, ‖m.coeff.Aadj t r-m.coeff.Aadj t s‖ ≤ (C : ℝ)*|(r : ℝ)-(s : ℝ)|) := by
  obtain ⟨Bg,Cg,hGS,hGT⟩ := m.characteristic_geometry hT hρ h K hReg
  obtain ⟨hBound,_,C,_,hDiff,_⟩ := actual_averageMatrix_geometry hT hρ hmom h K hReg
    (Function.uncurry (continuumStatePartial φ)) (2*K) (lipschitz_jointStatePartial K hReg)
    (fun v => hReg.state_bound v.1 v.2) m.G Bg Cg hGS hGT m.characteristic_law
  refine ⟨C,?_,?_,?_,?_⟩
  · intro t s
    apply norm_Lp_operator_le_of_ae_apply _ K.coe_nonneg
    intro u
    filter_upwards [m.forward_matrix t s u] with x hx
    rw [hx]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hBound t s x) (norm_nonneg _))
  · intro t s
    apply norm_Lp_operator_le_of_ae_apply _ K.coe_nonneg
    intro u
    filter_upwards [m.adjoint_matrix t s u] with xy hx
    rw [hx]
    refine (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact hBound t s xy.1
  · intro t r s
    apply norm_Lp_operator_sub_le_of_ae_sub _ _ (by positivity)
    intro u
    filter_upwards [m.forward_matrix t r u, m.forward_matrix t s u, hDiff t r s] with x hr hs hd
    rw [hr,hs,← ContinuousLinearMap.sub_apply]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  · intro t r s
    apply norm_Lp_operator_sub_le_of_ae_sub _ _ (by positivity)
    intro u
    have hD := ae_of_ae_map measurable_fst.aemeasurable (hDiff t r s)
    filter_upwards [m.adjoint_matrix t r u, m.adjoint_matrix t s u, hD] with x hr hs hd
    rw [hr,hs,← ContinuousLinearMap.sub_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
    exact hd

set_option maxHeartbeats 1800000 in
include hT hρ h hReg in
/-- Exact geometry of the original B·P row, with the observed P(t,s)
variation retained in the second term. -/
theorem PhysicalResponseModel.exactStateB_geometry (hmom : InitialPathMoment μ₀)
    (K₃ : ℝ≥0) (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (hZZ : ∀ q, ‖stateStatePartial φ q‖ ≤ (K : ℝ)) :
    ∃ BC DC : ℝ≥0,
      (∀ t s, ‖m.cross_matrix t s‖ ≤ (BC : ℝ)) ∧
      (∀ t r s, ‖m.cross_matrix t r-m.cross_matrix t s‖ ≤ (DC : ℝ)*|(r : ℝ)-(s : ℝ)|) := by
  obtain ⟨Bg,Cg,hGS,hGT⟩ := m.characteristic_geometry hT hρ h K hReg
  obtain ⟨Dz,M,hDz,hM,hDepth⟩ := actual_profile_depth_difference hρ h K hReg
  obtain ⟨B₂,hB₂⟩ := lipschitz_stateStatePartial φ K₃ h₃ hK₃
  obtain ⟨hBound,_,C,_,hDiff,_⟩ := actual_averageMatrix_geometry hT hρ hmom h K hReg
    (stateStatePartial φ) B₂ hB₂ hZZ m.G Bg Cg hGS hGT m.characteristic_law
  let BC : ℝ≥0 := ⟨(K : ℝ)*M, by positivity⟩
  let DC : ℝ≥0 := ⟨(C : ℝ)*M+(K : ℝ)*Dz, by positivity⟩
  refine ⟨BC,DC,?_,?_⟩
  · intro t s
    apply ContinuousLinearMap.opNorm_le_bound _ BC.coe_nonneg
    intro u
    rw [← norm_terminalDataLift ρ u]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [m.cross_matrix_apply t s u, terminalDataLift_ae_apply ρ u,
      (hDepth t).1] with xy hx hu hp
    rw [hx,hu]
    let A := depthAverageMatrix (stateStatePartial φ) (μ t) s (z t s xy.1)
    change ‖adjointAction A (p t s xy.1 xy.2) (u xy.1)‖ ≤ _
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_adjointAction_le _ _).trans
        (mul_le_mul (hBound t s xy.1) (hp s) (norm_nonneg _) K.coe_nonneg)) (norm_nonneg _))
  · intro t r s
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    rw [ContinuousLinearMap.sub_apply, ← norm_terminalDataLift ρ u]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    have hDs := ae_of_ae_map measurable_fst.aemeasurable (hDiff t r s)
    filter_upwards [m.cross_matrix_apply t r u, m.cross_matrix_apply t s u,
      Lp.coeFn_sub (m.cross_matrix t r u) (m.cross_matrix t s u),
      terminalDataLift_ae_apply ρ u, (hDepth t).1, (hDepth t).2.2 r s, hDs] with xy hr hs he hu hp hpd hAd
    rw [he,Pi.sub_apply,hr,hs,hu]
    let Ar := depthAverageMatrix (stateStatePartial φ) (μ t) r (z t r xy.1)
    let As := depthAverageMatrix (stateStatePartial φ) (μ t) s (z t s xy.1)
    let Jr := adjointAction Ar (p t r xy.1 xy.2)
    let Js := adjointAction As (p t s xy.1 xy.2)
    change ‖Jr (u xy.1) - Js (u xy.1)‖ ≤ _
    rw [← ContinuousLinearMap.sub_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (norm_adjointAction_sub_le _ _ _ _).trans ?_
    calc
      _ ≤ ((C : ℝ)*|(r : ℝ)-(s : ℝ)|)*M+(K : ℝ)*(Dz*|(r : ℝ)-(s : ℝ)|) :=
        add_le_add (mul_le_mul hAd (hp r) (norm_nonneg _) (by positivity))
          (mul_le_mul (hBound t s xy.1) hpd (norm_nonneg _) K.coe_nonneg)
      _ = _ := by dsimp [DC]; ring

end CompositionalNetwork.CLT
