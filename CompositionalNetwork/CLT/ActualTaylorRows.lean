module

public import CompositionalNetwork.CLT.ActualRemainderDerivative

/-! Actual deterministic row estimates in the fluctuation comparison.
The scaled transpose row is used both at adjoint-layer scale δ and at
parameter-training scale δ⁻¹. -/

public section
namespace CompositionalNetwork.CLT

open scoped NNReal

variable {Z Θ E : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [InnerProductSpace ℝ Z] [CompleteSpace Z] [NormedSpace ℝ Θ] in
theorem lipschitz_uncurry_from_partials
    {F : Type*} [NormedAddCommGroup F] {f : Z → Θ → F} {K : ℝ≥0}
    (hZ : ∀ a, LipschitzWith K (fun z => f z a)) (hΘ : ∀ z, LipschitzWith K (f z)) :
    LipschitzWith (K + K) (Function.uncurry f) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  change ‖f x.1 x.2 - f y.1 y.2‖ ≤ ((K : ℝ) + K) * ‖x - y‖
  have hz : ‖x.1 - y.1‖ ≤ ‖x - y‖ := norm_fst_le (x - y)
  have hq : ‖x.2 - y.2‖ ≤ ‖x - y‖ := norm_snd_le (x - y)
  calc
    _ ≤ ‖f x.1 x.2 - f y.1 x.2‖ + ‖f y.1 x.2 - f y.1 y.2‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ (K : ℝ) * ‖x.1 - y.1‖ + (K : ℝ) * ‖x.2 - y.2‖ :=
      add_le_add ((hZ x.2).norm_sub_le _ _) ((hΘ y.1).norm_sub_le _ _)
    _ ≤ (K : ℝ) * ‖x-y‖ + (K : ℝ) * ‖x-y‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hz K.coe_nonneg) (mul_le_mul_of_nonneg_left hq K.coe_nonneg)
    _ = _ := (add_mul ..).symm

omit [CompleteSpace Z] in
theorem lipschitz_jointForwardDerivative
    {φ : Z → Θ → Z} {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K) :
    LipschitzWith ((K + K) + (K + K)) (fderiv ℝ (Function.uncurry φ)) := by
  have hd := hReg.smooth.differentiable (by decide)
  have hz := lipschitz_uncurry_from_partials hReg.statePartial_state_lipschitz hReg.statePartial_parameter_lipschitz
  have hθ := lipschitz_uncurry_from_partials hReg.parameterPartial_state_lipschitz hReg.parameterPartial_parameter_lipschitz
  apply LipschitzWith.of_dist_le_mul (f := fderiv ℝ (Function.uncurry φ))
  intro x y
  rw [dist_eq_norm (fderiv ℝ (Function.uncurry φ) x) (fderiv ℝ (Function.uncurry φ) y), dist_eq_norm x y]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖(fderiv ℝ (Function.uncurry φ) x) v - (fderiv ℝ (Function.uncurry φ) y) v‖ ≤ _
  obtain ⟨z,a⟩ := x
  obtain ⟨z',a'⟩ := y
  obtain ⟨g,q⟩ := v
  rw [jointDerivative_split hd, jointDerivative_split hd]
  change ‖(continuumStatePartial φ z a g + continuumParameterPartial φ z a q) -
    (continuumStatePartial φ z' a' g + continuumParameterPartial φ z' a' q)‖ ≤ _
  have hZ : ‖(continuumStatePartial φ z a - continuumStatePartial φ z' a') g‖ ≤
      ((K + K : ℝ≥0) : ℝ) * ‖(z,a) - (z',a')‖ * ‖(g,q)‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul ((hz.norm_sub_le (z,a) (z',a'))) (norm_fst_le (g,q)) (norm_nonneg _) (by positivity))
  have hΘ : ‖(continuumParameterPartial φ z a - continuumParameterPartial φ z' a') q‖ ≤
      ((K + K : ℝ≥0) : ℝ) * ‖(z,a) - (z',a')‖ * ‖(g,q)‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul ((hθ.norm_sub_le (z,a) (z',a'))) (norm_snd_le (g,q)) (norm_nonneg _) (by positivity))
  calc
    _ = ‖(continuumStatePartial φ z a - continuumStatePartial φ z' a') g +
         (continuumParameterPartial φ z a - continuumParameterPartial φ z' a') q‖ := by
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply]
      congr 1
      abel
    _ ≤ _ := (norm_add_le _ _).trans ((add_le_add hZ hΘ).trans_eq (by
      push_cast
      ring))

omit [CompleteSpace Z] in
/-- The literal forward row coefficient of (263), with genuine separate J and K. -/
theorem norm_actualForwardTaylorRow_le {φ : Z → Θ → Z} {K : ℝ≥0}
    (hReg : ContinuumResidualRegularity φ K) (z g : Z) (a q : Θ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖δ • (φ (z + δ • g) (a + δ • q) - φ z a -
      δ • (continuumStatePartial φ z a g + continuumParameterPartial φ z a q))‖
      ≤ ((K + K : ℝ≥0) + (K + K) : ℝ≥0) * (δ ^ 3 * (‖g‖ ^ 2 + ‖q‖ ^ 2)) := by
  have hd := hReg.smooth.differentiable (by decide)
  have h := norm_scaled_forwardTaylor_le (fun x => (hd x).hasFDerivAt)
    (lipschitz_jointForwardDerivative hReg) (z,a) g q hδ
  rw [jointDerivative_split hd] at h
  change ‖δ • (φ (z + δ • g) (a + δ • q) - φ z a -
      δ • (continuumStatePartial φ z a g + continuumParameterPartial φ z a q))‖ ≤ _ at h
  simpa only [mul_assoc] using h

/-- Common physical adjoint/parameter Taylor formula before data integration.
It controls the full genuine post-layer adjoint with the unshifted base
coefficient, and does not silently drop its strict-suffix shift. -/
theorem norm_jointTransposeTaylorRow_le
    (A : Z × Θ → E →L[ℝ] Z) (hD : Differentiable ℝ A)
    {L W : ℝ≥0} (hA : LipschitzWith L A) (hW : LipschitzWith W (fderiv ℝ A))
    (x : Z × Θ) (g : Z) (q : Θ) (p p' h : Z) {δ M S K : ℝ}
    (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hP : ‖p‖ ≤ M) (hPstep : ‖p' - p‖ ≤ S * δ ^ 2) (hK' : ‖A (x + δ • (g,q))‖ ≤ K) :
    ‖(A (x + δ • (g,q))).adjoint (p' + δ • h) - (A x).adjoint p -
      δ • ((A x).adjoint h + (fderiv ℝ A x (g,q)).adjoint p)‖
      ≤ δ ^ 2 * ((W * M + (L : ℝ) / 2) * (‖g‖ ^ 2 + ‖q‖ ^ 2) + (L : ℝ) / 2 * ‖h‖ ^ 2 + K * S) := by
  have hFirst : ‖A (x + δ • (g,q)) - A x‖ ≤ (L : ℝ) * δ * ‖(g,q)‖ := by
    have ht := hA.norm_sub_le (x + δ • (g,q)) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ, ← mul_assoc] at ht
    exact ht
  have hSecond : ‖A (x + δ • (g,q)) - A x - δ • fderiv ℝ A x (g,q)‖
      ≤ (W : ℝ) * δ ^ 2 * ‖(g,q)‖ ^ 2 := by
    have ht := norm_firstOrderTaylor_le (fun v => (hD v).hasFDerivAt) hW x (δ • (g,q))
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ, mul_pow, ← mul_assoc] at ht
    exact ht
  have ht := norm_transposeTaylorRemainder_le (A x) (A (x + δ • (g,q)))
    (fderiv ℝ A x (g,q)) p p' h hδ W.coe_nonneg L.coe_nonneg hK hP hPstep hK' hFirst hSecond
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg δ))
  calc
    _ = ((W : ℝ) * M + (L : ℝ) / 2) * ‖(g,q)‖ ^ 2 + (L : ℝ) / 2 * ‖h‖ ^ 2 + K * S := by ring
    _ ≤ _ := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (norm_prod_sq_le_add_sq g q) (by positivity)) le_rfl) le_rfl

end CompositionalNetwork.CLT
