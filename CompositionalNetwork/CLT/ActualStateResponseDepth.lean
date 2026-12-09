import CompositionalNetwork.CLT.PhysicalResponseDepthPrimitive
import CompositionalNetwork.CLT.CoupledStateDepthModulus

/-! Actual C.11 response estimates for a depth-Lipschitz source, with
operator-norm bounds kept explicit for later substitution. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory
open scoped Interval NNReal

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable {T : ℝ} (hT : 0 ≤ T) {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ]
  {φ : Z → Θ → Z} {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
  (m : PhysicalResponseModel T ρ φ μ₀ μ z p)

set_option maxHeartbeats 800000 in
omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X]
  [BorelSpace Z] [SecondCountableTopology Z] [IsProbabilityMeasure ρ] in
theorem PhysicalResponseModel.response_uniform_bounds :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (w : PhysicalResponseModel.PhysicalForcing T ρ),
    (∀ t s, ‖((m.coeff.solve hT w).1 t).1 s‖ ≤ R*‖w‖) ∧
    (∀ t s, ‖((m.coeff.solve hT w).1 t).2 s‖ ≤ R*‖w‖) ∧
    (∀ t q, ‖m.responseRepresentative hT w t q‖ ≤ R*‖w‖) := by
  obtain ⟨R,hR,hJ⟩ := m.point.joint_response_bound hT
  refine ⟨R,hR.le,?_⟩
  intro w
  let y := m.coeff.solve hT w
  let G := pathOperator (.const _ (ContinuousLinearMap.fst ℝ
    (DepthResponse (ForwardDataHilbert ρ)) (DepthResponse (AdjointDataHilbert ρ)))) y.1
  let H := pathOperator (.const _ (ContinuousLinearMap.snd ℝ
    (DepthResponse (ForwardDataHilbert ρ)) (DepthResponse (AdjointDataHilbert ρ)))) y.1
  have ht (t : Icc (0 : ℝ) T) (q : Depth × Θ) :
      ‖G‖+‖H‖+‖m.responseRepresentative hT w t q‖ ≤ R*‖w‖ := hJ w t q
  have hG (t : Icc (0 : ℝ) T) : G t = (y.1 t).1 := by
    simp [G,pathOperator_apply]
  have hH (t : Icc (0 : ℝ) T) : H t = (y.1 t).2 := by
    simp [H,pathOperator_apply]
  refine ⟨?_,?_,?_⟩
  · intro t s
    change ‖(y.1 t).1 s‖ ≤ _
    rw [← hG t]
    refine (ContinuousMap.norm_coe_le_norm _ _).trans ((ContinuousMap.norm_coe_le_norm _ _).trans ?_)
    exact (le_add_of_nonneg_right (norm_nonneg H)).trans
      ((le_add_of_nonneg_right (norm_nonneg (m.responseRepresentative hT w t (s,0)))).trans (ht t (s,0)))
  · intro t s
    change ‖(y.1 t).2 s‖ ≤ _
    rw [← hH t]
    refine (ContinuousMap.norm_coe_le_norm _ _).trans ((ContinuousMap.norm_coe_le_norm _ _).trans ?_)
    exact (le_add_of_nonneg_left (norm_nonneg G)).trans
      ((le_add_of_nonneg_right (norm_nonneg (m.responseRepresentative hT w t (s,0)))).trans (ht t (s,0)))
  · intro t q
    exact (le_add_of_nonneg_left (add_nonneg (norm_nonneg G) (norm_nonneg H))).trans (ht t q)

set_option maxHeartbeats 1500000 in
omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X]
  [BorelSpace Z] [SecondCountableTopology Z] [IsProbabilityMeasure ρ] in
/-- Actual uniform G/H slope (249)–(250), with explicit and width-free
constants, for any given Lipschitz forcing w. -/
theorem PhysicalResponseModel.state_depth_lipschitz
    (w : PhysicalResponseModel.PhysicalForcing T ρ)
    {K BC BD BB R LW : ℝ} (hK : 0 ≤ K) (hBC : 0 ≤ BC)
    (hBD : 0 ≤ BD) (hBB : 0 ≤ BB) (hR : 0 ≤ R) (_hLW : 0 ≤ LW)
    (hA : ∀ t s, ‖m.coeff.A t s‖ ≤ K)
    (hAdj : ∀ t s, ‖m.coeff.Aadj t s‖ ≤ K)
    (hB : ∀ t s, ‖m.cross_matrix t s‖ ≤ BB)
    (hC : ∀ t q, ‖m.forward_parameter_matrix t q‖ ≤ BC)
    (hD : ∀ t q, ‖m.adjoint_parameter_matrix t q‖ ≤ BD)
    (hCm : ∀ t, Continuous (m.forward_parameter_matrix t))
    (hDm : ∀ t, Continuous (m.adjoint_parameter_matrix t))
    (hG : ∀ t s, ‖((m.coeff.solve hT w).1 t).1 s‖ ≤ R)
    (hH : ∀ t s, ‖((m.coeff.solve hT w).1 t).2 s‖ ≤ R)
    (hQ : ∀ t q, ‖m.responseRepresentative hT w t q‖ ≤ R)
    (hwg : ∀ t (r s : Depth), ‖(w t).1 s-(w t).1 r‖ ≤ LW*|(s : ℝ)-(r : ℝ)|)
    (hwh : ∀ t (r s : Depth), ‖(w t).2 s-(w t).2 r‖ ≤ LW*|(s : ℝ)-(r : ℝ)|) :
    let S := LW+(K+BC+BD+BB)*R
    ∀ t (r s : Depth),
      (‖((m.coeff.solve hT w).1 t).1 s-((m.coeff.solve hT w).1 t).1 r‖ ≤ S*|(s : ℝ)-(r : ℝ)|) ∧
      (‖((m.coeff.solve hT w).1 t).2 s-((m.coeff.solve hT w).1 t).2 r‖ ≤ S*|(s : ℝ)-(r : ℝ)|) := by
  let y := m.coeff.solve hT w
  let S := LW+(K+BC+BD+BB)*R
  have hOrd (t : Icc (0 : ℝ) T) (r s : Depth) (hrs : r ≤ s) :
      (‖(y.1 t).1 s-(y.1 t).1 r‖ ≤ S*((s : ℝ)-(r : ℝ))) ∧
      (‖(y.1 t).2 s-(y.1 t).2 r‖ ≤ S*((s : ℝ)-(r : ℝ))) := by
    have hδ := sub_nonneg.mpr (show (r : ℝ) ≤ (s : ℝ) from hrs)
    have hCD := m.boundedParameter_primitive_depthDifference hT w t r s hrs BC BD R hBC hBD
      (hC t) (hD t) (hCm t) (hDm t) (hQ t)
    let f : DepthResponse (AdjointDataHilbert ρ) :=
      ⟨fun q => m.cross_matrix t q ((y.1 t).1 q),
        (m.cross_matrix t).continuous.clm_apply (y.1 t).1.continuous⟩
    have hf (q : Depth) : ‖f q‖ ≤ BB*R :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hB t q) (hG t q) (norm_nonneg _) hBB)
    have hBint : ‖m.coeff.B t (y.1 t).1 s-m.coeff.B t (y.1 t).1 r‖ ≤ BB*R*((s : ℝ)-(r : ℝ)) := by
      rw [m.cross_integral, m.cross_integral]
      exact (bounded_continuousDepth_integralDifferences f (BB*R) hf r s hrs).2
    have hAG (q : Depth) : ‖m.coeff.A t q ((y.1 t).1 q)‖ ≤ K*R :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hA t q) (hG t q) (norm_nonneg _) hK)
    have hAH (q : Depth) : ‖m.coeff.Aadj t q ((y.1 t).2 q)‖ ≤ K*R :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hAdj t q) (hH t q) (norm_nonneg _) hK)
    obtain ⟨a,b⟩ := coupledStateResponse_depthModulus m.coeff hT w
      (m.coeff.solve_isSolution hT w) t r s hrs LW LW (BC*R) (BD*R) (BB*R) (K*R) (K*R)
      (by simpa only [abs_of_nonneg hδ] using hwg t r s)
      (by simpa only [abs_of_nonneg hδ] using hwh t r s)
      hCD.1 hCD.2 hBint hAG hAH
    refine ⟨a.trans (mul_le_mul_of_nonneg_right ?_ hδ),
      b.trans (mul_le_mul_of_nonneg_right ?_ hδ)⟩
    · dsimp [S]; nlinarith only [mul_nonneg hBD hR, mul_nonneg hBB hR]
    · dsimp [S]; nlinarith only [mul_nonneg hBC hR]
  dsimp only
  intro t r s
  change (_ ≤ S*|(s : ℝ)-(r : ℝ)|) ∧ (_ ≤ S*|(s : ℝ)-(r : ℝ)|)
  rcases le_total r s with h | h
  · simpa only [abs_of_nonneg (sub_nonneg.mpr (show (r : ℝ) ≤ (s : ℝ) from h))] using hOrd t r s h
  · rw [abs_of_nonpos (sub_nonpos.mpr (show (s : ℝ) ≤ (r : ℝ) from h)), neg_sub]
    obtain ⟨b₁,b₂⟩ := hOrd t s r h
    exact ⟨by rwa [norm_sub_rev], by rwa [norm_sub_rev]⟩

end CompositionalNetwork.CLT
