module

public import CompositionalNetwork.CLT.ActualTaylorRows

/-! Both actual transpose rows at the depth scale δ = L^{-1/2}.
The adjoint state is the real post-layer one, not a proxy with no index shift. -/

public section
namespace CompositionalNetwork.CLT

open scoped NNReal

variable {Z Θ E : Type*}
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Raw nonlinear difference before the outer scaling in the finite equation. -/
@[expose] noncomputable def transposeRowRemainder (A : Z × Θ → E →L[ℝ] Z)
    (x : Z × Θ) (g : Z) (q : Θ) (p p' h : Z) (δ : ℝ) : E :=
  (A (x + δ • (g,q))).adjoint (p' + δ • h) - (A x).adjoint p -
      δ • ((A x).adjoint h + (fderiv ℝ A x (g,q)).adjoint p)

theorem normalizedRemainder_scales
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (r : V) {B δ : ℝ} (hδ : 0 < δ)
    (h : ‖r‖ ≤ δ ^ 2 * B) :
    ‖δ • r‖ ≤ δ ^ 3 * B ∧ ‖(-δ⁻¹) • r‖ ≤ δ * B := by
  refine ⟨?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ.le]
    exact (mul_le_mul_of_nonneg_left h hδ.le).trans_eq (by ring)
  · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (inv_nonneg.mpr hδ.le)]
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hδ.le)).trans_eq (by
      have hh : δ⁻¹ * δ = 1 := inv_mul_cancel₀ hδ.ne'
      calc
        δ⁻¹ * (δ ^ 2 * B) = (δ⁻¹ * δ) * (δ * B) := by ring
        _ = δ * B := by rw [hh, one_mul])

set_option maxHeartbeats 800000 in
private theorem exists_transposeRowQuadratic_bound
    (A : Z × Θ → E →L[ℝ] Z) (hD : Differentiable ℝ A)
    {L W : ℝ≥0} (hA : LipschitzWith L A) (hW : LipschitzWith W (fderiv ℝ A))
    {M S K : ℝ} (hM : 0 ≤ M) (hS : 0 ≤ S) (hK : 0 ≤ K) (hK' : ∀ x, ‖A x‖ ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Z × Θ) (g : Z) (q : Θ) (p p' h : Z) (δ : ℝ),
      0 < δ → ‖p‖ ≤ M → ‖p' - p‖ ≤ S * δ ^ 2 →
      ‖δ • transposeRowRemainder A x g q p p' h δ‖
          ≤ C * δ ^ 3 * (1 + ‖g‖ ^ 2 + ‖q‖ ^ 2 + ‖h‖ ^ 2) ∧
      ‖(-δ⁻¹) • transposeRowRemainder A x g q p p' h δ‖
          ≤ C * δ * (1 + ‖g‖ ^ 2 + ‖q‖ ^ 2 + ‖h‖ ^ 2) := by
  let C : ℝ := (W : ℝ) * M + (L : ℝ) + K * S
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hC₁ : (W : ℝ) * M + (L : ℝ) / 2 ≤ C := by
    dsimp [C]
    linarith only [L.coe_nonneg, mul_nonneg hK hS]
  have hC₂ : (L : ℝ) / 2 ≤ C := by
    dsimp [C]
    linarith only [L.coe_nonneg, mul_nonneg W.coe_nonneg hM, mul_nonneg hK hS]
  have hC₃ : K * S ≤ C := by
    dsimp [C]
    linarith only [L.coe_nonneg, mul_nonneg W.coe_nonneg hM]
  refine ⟨C, hC, ?_⟩
  intro x g q p p' h δ hδ hP hp
  have hb := norm_jointTransposeTaylorRow_le A hD hA hW x g q p p' h hδ.le hM hK hP hp (hK' _)
  have hQ :
      ‖transposeRowRemainder A x g q p p' h δ‖
      ≤ δ ^ 2 * (C * (1 + ‖g‖ ^ 2 + ‖q‖ ^ 2 + ‖h‖ ^ 2)) := by
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg δ))
    calc
      _ ≤ C * (‖g‖ ^ 2 + ‖q‖ ^ 2) + C * ‖h‖ ^ 2 + C :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right hC₁ (by positivity))
          (mul_le_mul_of_nonneg_right hC₂ (sq_nonneg _))) hC₃
      _ = _ := by ring
  obtain ⟨h1,h2⟩ := normalizedRemainder_scales _ hδ hQ
  constructor
  · exact h1.trans_eq (by ring)
  · exact h2.trans_eq (by ring)

omit [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup E] in
/-- (269), at the literal original residual's state Jacobian,
before taking the data L² norm. -/
theorem exists_actualAdjointRemainderRow
    {φ : Z → Θ → Z} {K K₃ : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hB : JointThirdBound φ K₃)
    {M S : ℝ} (hM : 0 ≤ M) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Z × Θ) (g : Z) (q : Θ) (p p' h : Z) (δ : ℝ),
      0 < δ → ‖p‖ ≤ M → ‖p' - p‖ ≤ S * δ ^ 2 →
      ‖δ • transposeRowRemainder (Function.uncurry (continuumStatePartial φ)) x g q p p' h δ‖
          ≤ C * δ ^ 3 * (1 + ‖g‖ ^ 2 + ‖q‖ ^ 2 + ‖h‖ ^ 2) := by
  obtain ⟨hd, W, hW⟩ := exists_actualStateJacobianTaylor h₃ K₃ hB
  have hA := lipschitz_uncurry_from_partials hReg.statePartial_state_lipschitz hReg.statePartial_parameter_lipschitz
  obtain ⟨C, hC, h⟩ := exists_transposeRowQuadratic_bound _ hd hA hW hM hS K.coe_nonneg
    (fun x => hReg.state_bound x.1 x.2)
  exact ⟨C, hC, fun x g q p p' v δ hd hp hp' => (h x g q p p' v δ hd hp hp').1⟩

set_option maxHeartbeats 800000 in
/-- (277), at the literal original parameter Jacobian before data averaging.
The reciprocal scale corresponds to the actual finite gradient flow. -/
theorem exists_actualParameterRemainderRow
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {φ : Z → U → Z} {K K₃ : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hB : JointThirdBound φ K₃)
    {M S : ℝ} (hM : 0 ≤ M) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Z × U) (g : Z) (q : U) (p p' h : Z) (δ : ℝ),
      0 < δ → ‖p‖ ≤ M → ‖p' - p‖ ≤ S * δ ^ 2 →
      ‖(-δ⁻¹) • transposeRowRemainder (Function.uncurry (continuumParameterPartial φ)) x g q p p' h δ‖
          ≤ C * δ * (1 + ‖g‖ ^ 2 + ‖q‖ ^ 2 + ‖h‖ ^ 2) := by
  obtain ⟨hd, W, hW⟩ := exists_actualParameterJacobianTaylor h₃ K₃ hB
  have hA := lipschitz_uncurry_from_partials hReg.parameterPartial_state_lipschitz hReg.parameterPartial_parameter_lipschitz
  obtain ⟨C, hC, h⟩ := exists_transposeRowQuadratic_bound _ hd hA hW hM hS K.coe_nonneg
    (fun x => hReg.parameter_bound x.1 x.2)
  exact ⟨C, hC, fun x g q p p' v δ hd hp hp' => (h x g q p p' v δ hd hp hp').2⟩

end CompositionalNetwork.CLT
