import CompositionalNetwork.ContinuumActualCharacteristic
import CompositionalNetwork.ContinuumMomentLaw
import CompositionalNetwork.LLN.SamplingMoments

/-! The true characteristic and same initial path in C.1(iii). -/
namespace CompositionalNetwork
open MeasureTheory Filter Set
open scoped NNReal ENNReal

variable {X Z Θ : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

/-- All coordinate characteristics satisfying the actual initial value
problem share its joint modulus and its pushed marginals. Taking their two
different depth evaluations on one initial path yields the exact mean
coupling cost. -/
theorem FiniteContinuumPathLawSolution.sampling_characteristic_moduli
    {T : ℝ} (hT : 0 ≤ T) {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z} {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀] (hMom : InitialPathMoment μ₀)
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (G : ℝ → Depth → Θ → Θ)
    (hG0 : ∀ s a, G 0 s a = a)
    (hGD : ∀ s a t, t ∈ Icc (0 : ℝ) T → HasDerivWithinAt (fun u => G u s a)
      (continuumCoordinateVelocity ρ φ (z t) (p t) s (G t s a)) (Icc 0 T) t) :
    ∃ A : ℝ, 0 ≤ A ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ s, Continuous (G t s) ∧
        depthMarginal (μ t) s = (depthMarginal μ₀ s).map (G t s)) ∧
      ∀ t ∈ Icc (0 : ℝ) T, ∀ t' ∈ Icc (0 : ℝ) T, ∀ s r : Depth,
        (∀ a b, ‖G t s a - G t' r b‖ ≤ A * (|t - t'| + |(s:ℝ)-(r:ℝ)| + ‖a-b‖)) ∧
        Integrable (fun γ : ParameterPath Θ => ‖G t s (γ s) - G t' r (γ r)‖) μ₀ ∧
        (∫ γ : ParameterPath Θ, ‖G t s (γ s) - G t' r (γ r)‖ ∂μ₀) ≤ A*(|t-t'|+|(s:ℝ)-(r:ℝ)|) := by
  obtain ⟨B, C, G', hB, _, hG'0, hG'D, hGS, hGT, hGC, hGL⟩ :=
    h.actual_coordinateCharacteristic hT hρ K hReg
  obtain ⟨K', hK', hv⟩ := h.depthVelocity_Lipschitz hρ K hReg
  have hEq (t : ℝ) (ht : t ∈ Icc 0 T) (s : Depth) (a : Θ) : G t s a = G' t s a := by
    have H := norm_characteristic_sub_le hK' hv s s (hGD s a) (hG'D s a) t ht
    simp only [hG0, hG'0, sub_self, norm_zero, abs_zero, add_zero, zero_mul] at H
    exact sub_eq_zero.mp (norm_le_zero_iff.mp H)
  have hC (t : ℝ) (ht : t ∈ Icc 0 T) (s : Depth) : Continuous (G t s) := by
    rw [show G t s = G' t s from funext (hEq t ht s)]
    let e : Θ → Icc (0 : ℝ) T × Depth × Θ := fun a => (⟨t,ht⟩,s,a)
    have he : Continuous e := continuous_const.prodMk (continuous_const.prodMk continuous_id)
    exact hGC.comp he
  obtain ⟨M, hM, hm⟩ := hMom.increments
  let E := Real.exp (C*T)
  let A := B + E*(Real.sqrt M+1)
  have he : 0 ≤ E := Real.exp_nonneg _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hBA : B ≤ A := le_add_of_nonneg_right (by positivity)
  have hEA : E ≤ A := by
    dsimp [A]
    nlinarith only [hB, mul_nonneg he (Real.sqrt_nonneg M)]
  refine ⟨A,hA,fun t ht s => ⟨hC t ht s, ?_⟩, ?_⟩
  · rw [show G t s = G' t s from funext (hEq t ht s)]
    exact hGL t ht s
  intro t ht t' ht' s r
  let dt := |t-t'|
  let ds := |(s:ℝ)-(r:ℝ)|
  let X (γ : ParameterPath Θ) := dist (γ s) (γ r)
  have hS a b : ‖G t s a - G t' r b‖ ≤ (‖a-b‖+ds)*E+B*dt := by
    rw [hEq t ht s a, hEq t' ht' r b]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (G' t r b) _).trans
      (add_le_add (hGS t ht s r a b) (hGT t ht t' ht' r b))
  obtain ⟨hXI, hX2, hXM⟩ := depthMoment_bochner_of_lintegral s r hM (hm s r)
  have hEQ :
      (∫ γ : ParameterPath Θ, ‖X γ - (∫ γ, X γ ∂μ₀)‖^2 ∂μ₀) =
        (∫ γ, X γ^2 ∂μ₀) - (∫ γ, X γ ∂μ₀)^2 := by
    have H := integral_norm_sub_mean_sq (μ := μ₀) hXI
      (by simpa only [X, Real.norm_eq_abs, sq_abs] using hX2)
    simpa only [X, Real.norm_eq_abs, sq_abs] using H.2
  have hMeanSq : (∫ γ, X γ ∂μ₀)^2 ≤ (∫ γ, X γ^2 ∂μ₀) := by
    apply sub_nonneg.mp
    rw [← hEQ]
    exact integral_nonneg (fun _ => sq_nonneg _)
  have hMean : (∫ γ, X γ ∂μ₀) ≤ Real.sqrt M * ds :=
    le_of_sq_le_sq (hMeanSq.trans hXM) (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
  have hXI' : Integrable X μ₀ := hXI
  have hDom₀ : Integrable (fun γ => (X γ+ds)*E) μ₀ :=
    (hXI'.add (integrable_const ds)).mul_const E
  have hDom : Integrable (fun γ => (X γ+ds)*E+B*dt) μ₀ :=
    hDom₀.add (integrable_const (B*dt))
  have hF (γ : ParameterPath Θ) : ‖G t s (γ s) - G t' r (γ r)‖ ≤ (X γ+ds)*E+B*dt := by
    simpa only [X, dist_eq_norm] using hS (γ s) (γ r)
  have hCont : Continuous (fun γ : ParameterPath Θ => ‖G t s (γ s) - G t' r (γ r)‖) :=
    (((hC t ht s).comp (continuous_eval_const s)).sub
      ((hC t' ht' r).comp (continuous_eval_const r))).norm
  refine ⟨?_, hDom.mono' hCont.aestronglyMeasurable
    (Eventually.of_forall fun γ => by simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hF γ),
    ?_⟩
  · intro a b
    apply (hS a b).trans
    have h₁ := mul_le_mul_of_nonneg_left hEA (add_nonneg (norm_nonneg (a-b)) (abs_nonneg ((s:ℝ)-(r:ℝ))))
    have h₂ := mul_le_mul_of_nonneg_right hBA (abs_nonneg (t-t'))
    linarith only [h₁, h₂, show (‖a-b‖+ds)*A+A*dt = A*(dt+ds+‖a-b‖) by ring]
  · apply (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hDom
      (Eventually.of_forall hF)).trans
    rw [integral_add hDom₀ (integrable_const (B*dt)),
      integral_mul_const, integral_add hXI' (integrable_const ds)]
    simp only [integral_const, probReal_univ, one_smul]
    have hi := mul_le_mul_of_nonneg_right (add_le_add hMean (le_refl ds)) he
    have ht' := mul_le_mul_of_nonneg_right hBA (abs_nonneg (t-t'))
    have hDA : E*(Real.sqrt M+1) ≤ A := le_add_of_nonneg_left hB
    have hs' := mul_le_mul_of_nonneg_right hDA (abs_nonneg ((s:ℝ)-(r:ℝ)))
    calc
      _ ≤ (Real.sqrt M*ds+ds)*E+B*dt := add_le_add hi le_rfl
      _ = B*dt + E*(Real.sqrt M+1)*ds := by ring
      _ ≤ _ := (add_le_add ht' hs').trans_eq (mul_add _ _ _).symm

end CompositionalNetwork
