module

public import CompositionalNetwork.Continuum
public import CompositionalNetwork.LLN.CoupledAveraging
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A common deterministic depth/matrix averaging estimate for the actual A and B rows. -/

public section
namespace CompositionalNetwork.CLT

open Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {Z Θ E : Type*} [NormedAddCommGroup Z]
  [NormedAddCommGroup Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [SecondCountableTopology Θ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact average over one evaluation of the full parameter path law. -/
@[expose] noncomputable def depthAverageMatrix (k : Z × Θ → E)
    (μ : Measure (ParameterPath Θ)) (s : Depth) (z : Z) : E :=
  ∫ γ, k (z, γ s) ∂μ

omit [MeasurableSpace Θ] [BorelSpace Θ] [NormedSpace ℝ E] in
theorem integrable_depthAverageMatrix (k : Z × Θ → E) (hk : Continuous k) {M : ℝ}
    (hM : ∀ w, ‖k w‖ ≤ M) (μ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ]
    (s : Depth) (z : Z) : Integrable (fun γ : ParameterPath Θ => k (z, γ s)) μ :=
  Integrable.of_bound
    ((hk.comp (continuous_const.prodMk continuous_id)).comp_aestronglyMeasurable
      (continuous_eval_const s).aestronglyMeasurable)
    M (Eventually.of_forall fun _ => hM _)

omit [NormedAddCommGroup Z] [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] in
theorem norm_depthAverageMatrix_le (k : Z × Θ → E) {M : ℝ}
    (hM : ∀ w, ‖k w‖ ≤ M) (μ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ]
    (s : Depth) (z : Z) : ‖depthAverageMatrix k μ s z‖ ≤ M := by
  simpa [depthAverageMatrix] using (norm_integral_le_of_norm_le_const (μ := μ)
      (Filter.Eventually.of_forall fun γ : ParameterPath Θ => hM (z, γ s)))

/-- The state argument and the label argument both use the same matrix function. -/
theorem depthAverageMatrix_eq_marginal (k : Z × Θ → E)
    (hk : Continuous k) (μ : Measure (ParameterPath Θ)) (s : Depth) (z : Z) :
    depthAverageMatrix k μ s z = ∫ a, k (z, a) ∂depthMarginal μ s := by
  unfold depthAverageMatrix depthMarginal
  exact (integral_map (measurable_depthEval s).aemeasurable
    (hk.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).symm

omit [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] [NormedSpace ℝ E] in
private theorem norm_prod_sub_apply_le_add (k : Z × Θ → E) (L : ℝ≥0)
    (hL : LipschitzWith L k) (x y : Z) (a b : Θ) :
    ‖k (x, a) - k (y, b)‖ ≤ (L : ℝ) * (‖x - y‖ + ‖a - b‖) := by
  have h := hL.dist_le_mul (x, a) (y, b)
  rw [dist_eq_norm (k (x, a)), dist_eq_norm (x, a)] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
  rw [Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

omit [MeasurableSpace Θ] [BorelSpace Θ] in
/-- State continuity is uniform over the true law and the depth coordinate. -/
theorem norm_depthAverageMatrix_state_sub_le (k : Z × Θ → E) (L : ℝ≥0)
    (hL : LipschitzWith L k) {M : ℝ} (hM : ∀ w, ‖k w‖ ≤ M)
    (μ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ] (s : Depth) (x y : Z) :
    ‖depthAverageMatrix k μ s x - depthAverageMatrix k μ s y‖ ≤ (L : ℝ) * ‖x - y‖ := by
  unfold depthAverageMatrix
  rw [← integral_sub (integrable_depthAverageMatrix k hL.continuous hM μ s x)
    (integrable_depthAverageMatrix k hL.continuous hM μ s y)]
  have H (γ : ParameterPath Θ) : ‖k (x, γ s) - k (y, γ s)‖ ≤ (L : ℝ) * ‖x - y‖ := by
    simpa only [sub_self, norm_zero, add_zero] using
      norm_prod_sub_apply_le_add k L hL x y (γ s) (γ s)
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall H)

omit [MeasurableSpace Θ] [BorelSpace Θ] in
/-- Exact depth modulus from the same random path in the two evaluations,
not from an assumed product coupling across depths. -/
theorem norm_depthAverageMatrix_depth_sub_le (k : Z × Θ → E) (L : ℝ≥0)
    (hL : LipschitzWith L k) {M : ℝ} (hM : ∀ w, ‖k w‖ ≤ M)
    (μ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ] (r s : Depth) (x y : Z)
    {B : ℝ} (hB : 0 ≤ B)
    (hDist : Integrable (fun γ : ParameterPath Θ => dist (γ r) (γ s)) μ)
    (hDistSq : Integrable (fun γ : ParameterPath Θ => dist (γ r) (γ s) ^ 2) μ)
    (hMoment : (∫ γ : ParameterPath Θ, dist (γ r) (γ s) ^ 2 ∂μ) ≤ B ^ 2) :
    ‖depthAverageMatrix k μ r x - depthAverageMatrix k μ s y‖ ≤ (L : ℝ) * (‖x - y‖ + B) := by
  let d (γ : ParameterPath Θ) := dist (γ r) (γ s)
  have hmean : (∫ γ, d γ ∂μ) ≤ B := by
    have hc := integral_norm_sub_mean_sq hDist (by simpa only [Real.norm_eq_abs, sq_abs] using hDistSq)
    have hvar := integral_nonneg (μ := μ)
      (f := fun γ => ‖d γ - ∫ w, d w ∂μ‖ ^ 2) fun _ => sq_nonneg _
    have hvarEq : (∫ γ, ‖d γ - ∫ w, d w ∂μ‖ ^ 2 ∂μ) =
        (∫ γ, d γ ^ 2 ∂μ) - (∫ γ, d γ ∂μ) ^ 2 := by
      simpa only [d, Real.norm_eq_abs, sq_abs] using hc.2
    rw [hvarEq] at hvar
    exact le_of_sq_le_sq ((sub_nonneg.mp hvar).trans hMoment) hB
  have hLabel : ‖depthAverageMatrix k μ r y - depthAverageMatrix k μ s y‖ ≤ (L : ℝ) * B := by
    unfold depthAverageMatrix
    rw [← integral_sub (integrable_depthAverageMatrix k hL.continuous hM μ r y)
      (integrable_depthAverageMatrix k hL.continuous hM μ s y)]
    have H (γ : ParameterPath Θ) : ‖k (y, γ r) - k (y, γ s)‖ ≤ (L : ℝ) * d γ := by
      simpa only [sub_self, norm_zero, zero_add, d, dist_eq_norm] using
        norm_prod_sub_apply_le_add k L hL y y (γ r) (γ s)
    refine (norm_integral_le_of_norm_le (hDist.const_mul (L : ℝ)) (Eventually.of_forall H)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hmean L.coe_nonneg
  calc
    _ ≤ ‖depthAverageMatrix k μ r x - depthAverageMatrix k μ r y‖ +
        ‖depthAverageMatrix k μ r y - depthAverageMatrix k μ s y‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le
        (depthAverageMatrix k μ r x - depthAverageMatrix k μ r y)
        (depthAverageMatrix k μ r y - depthAverageMatrix k μ s y)
    _ ≤ _ := by rw [mul_add]; exact add_le_add (norm_depthAverageMatrix_state_sub_le k L hL hM μ r x y) hLabel

/-- The C.5 estimate with the same initial-label receiver for both times. -/
theorem norm_depthAverageMatrix_time_sub_le (k : Z × Θ → E) (L : ℝ≥0)
    (hL : LipschitzWith L k) {M : ℝ} (hM : ∀ w, ‖k w‖ ≤ M)
    (μ ν : Measure (ParameterPath Θ)) (η₀ : Measure Θ) [IsProbabilityMeasure η₀]
    (s : Depth) (x y : Z) (G H : Θ → Θ) (hG : Measurable G) (hH : Measurable H)
    (hμ : depthMarginal μ s = η₀.map G) (hν : depthMarginal ν s = η₀.map H)
    {B : ℝ} (hB : ∀ a, ‖G a - H a‖ ≤ B) :
    ‖depthAverageMatrix k μ s x - depthAverageMatrix k ν s y‖ ≤ (L : ℝ) * (‖x - y‖ + B) := by
  have hF (z : Z) : Continuous (fun a => k (z, a)) :=
    hL.continuous.comp (continuous_const.prodMk continuous_id)
  rw [depthAverageMatrix_eq_marginal k hL.continuous μ s x,
    depthAverageMatrix_eq_marginal k hL.continuous ν s y, hμ, hν,
    integral_map hG.aemeasurable (hF x).aestronglyMeasurable,
    integral_map hH.aemeasurable (hF y).aestronglyMeasurable]
  have hIntG : Integrable (fun a => k (x, G a)) η₀ :=
    Integrable.of_bound ((hF x).comp_aestronglyMeasurable hG.aestronglyMeasurable)
      M (Eventually.of_forall fun a => hM _)
  have hIntH : Integrable (fun a => k (y, H a)) η₀ :=
    Integrable.of_bound ((hF y).comp_aestronglyMeasurable hH.aestronglyMeasurable)
      M (Eventually.of_forall fun a => hM _)
  rw [← integral_sub hIntG hIntH]
  have hpoint (a : Θ) : ‖k (x, G a) - k (y, H a)‖ ≤ (L : ℝ) * (‖x - y‖ + B) :=
    (norm_prod_sub_apply_le_add k L hL x y (G a) (H a)).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (hB a) _) L.coe_nonneg)
  simpa using norm_integral_le_of_norm_le_const (μ := η₀) (Eventually.of_forall hpoint)

end CompositionalNetwork.CLT
