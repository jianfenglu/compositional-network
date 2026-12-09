module

public import CompositionalNetwork.LLN.SamplingMoments

@[expose] public section

/-!
# Averaged coefficients from the actual depth-path coupling

Appendix A.2, (113)–(115), pp. 29–30. The input law is one path law: its
two coordinate evaluations need not be independent. This supplies the
averaging step from a verified second-moment displacement of those
evaluations without requiring an infimum over Wasserstein couplings.
-/

namespace CompositionalNetwork

open MeasureTheory

variable {Ω Θ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] [PseudoMetricSpace Θ]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Taking expectations against the actual two evaluated marginals
preserves the continuity of a coefficient controlled by their joint
second-moment displacement. The Lipschitz factor may include the
norm of the fixed state, as in (114), or be independent as in (115). -/
theorem norm_integral_map_sub_le_of_coupled_dist_sq
    {X Y : Ω → Θ} (hX : Measurable X) (hY : Measurable Y)
    (f : Θ → E) (hf : Measurable f)
    (hIntX : Integrable (fun ω => f (X ω)) μ)
    (hIntY : Integrable (fun ω => f (Y ω)) μ)
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hLip : ∀ x y, ‖f x - f y‖ ≤ C * dist x y)
    (hDist : Integrable (fun ω => dist (X ω) (Y ω)) μ)
    (hDistSq : Integrable (fun ω => dist (X ω) (Y ω) ^ 2) μ)
    (hMoment : (∫ ω, dist (X ω) (Y ω) ^ 2 ∂μ) ≤ B ^ 2) :
    ‖(∫ v, f v ∂(Measure.map X μ)) - (∫ v, f v ∂(Measure.map Y μ))‖ ≤ C * B := by
  let d (ω : Ω) := dist (X ω) (Y ω)
  have hc := integral_norm_sub_mean_sq hDist (by simpa only [Real.norm_eq_abs, sq_abs] using hDistSq)
  have hvar := integral_nonneg (μ := μ)
    (f := fun ω => ‖d ω - ∫ w, d w ∂μ‖ ^ 2) fun _ => sq_nonneg _
  have hvarEq : (∫ ω, ‖d ω - ∫ w, d w ∂μ‖ ^ 2 ∂μ) =
      (∫ ω, d ω ^ 2 ∂μ) - (∫ ω, d ω ∂μ) ^ 2 := by
    simpa only [d, Real.norm_eq_abs, sq_abs] using hc.2
  have hmeanSq : (∫ ω, d ω ∂μ) ^ 2 ≤ (∫ ω, d ω ^ 2 ∂μ) := by
    rw [hvarEq] at hvar
    exact sub_nonneg.mp hvar
  have hmean : (∫ ω, d ω ∂μ) ≤ B :=
    le_of_sq_le_sq (hmeanSq.trans hMoment) hB
  rw [integral_map hX.aemeasurable hf.aestronglyMeasurable,
    integral_map hY.aemeasurable hf.aestronglyMeasurable, ← integral_sub hIntX hIntY]
  have H := norm_integral_le_of_norm_le (hDist.const_mul C)
    (Filter.Eventually.of_forall fun ω => hLip (X ω) (Y ω))
  exact H.trans (by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hmean hC)

end CompositionalNetwork
