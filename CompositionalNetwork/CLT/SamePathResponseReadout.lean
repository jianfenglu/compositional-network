import CompositionalNetwork.CLT.InitialDepthLaw
import CompositionalNetwork.ContinuumMomentLaw
import CompositionalNetwork.LLN.SamplingMoments

/-! C.11: use the same full initial path for both depth labels. The law can
have unbounded labels; only the proven same-path increment moment enters. -/
namespace CompositionalNetwork.CLT
open MeasureTheory Set Filter
open scoped ENNReal

variable {Θ E : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]

omit [NormedSpace ℝ Θ] [IsProbabilityMeasure μ₀] in
/-- The actual expected C/D readout can be evaluated on the original path, never
on an independent reconstruction of the one-depth labels. -/
theorem samePathResponseReadout_eq_marginal (f : Depth × Θ → E)
    (hf : StronglyMeasurable f) (s : Depth) :
    (∫ a, f (s,a) ∂depthMarginal μ₀ s) =
      ∫ γ : ParameterPath Θ, f (s,γ s) ∂μ₀ := by
  exact integral_map (measurable_depthEval s).aemeasurable
    (hf.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable

omit [NormedSpace ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ] in
/-- From the exact initial second depth moment to an ordinary first moment for
the same path. A law of separately drawn labels would not give this estimate. -/
theorem integral_samePathLabelDist_le (r s : Depth) {C : ℝ} (hC : 0 ≤ C)
    (hMom : (∫⁻ γ, ENNReal.ofReal (‖γ r-γ s‖^2) ∂μ₀) ≤
      ENNReal.ofReal (C*|(r : ℝ)-(s : ℝ)|^2)) :
    Integrable (fun γ => dist (γ r) (γ s)) μ₀ ∧
      (∫ γ, dist (γ r) (γ s) ∂μ₀) ≤ Real.sqrt C * |(r : ℝ)-(s : ℝ)| := by
  obtain ⟨hi,hi₂,hB⟩ := depthMoment_bochner_of_lintegral r s hC hMom
  refine ⟨hi,?_⟩
  let d : ParameterPath Θ → ℝ := fun γ => dist (γ r) (γ s)
  have hs : (∫ γ, d γ ∂μ₀)^2 ≤ ∫ γ, d γ ^ 2 ∂μ₀ := by
    have h := (integral_norm_sub_mean_sq hi (by
      simpa only [d, Real.norm_eq_abs, sq_abs] using hi₂)).2
    have hn : 0 ≤ ∫ γ, ‖d γ - ∫ η, d η ∂μ₀‖^2 ∂μ₀ :=
      integral_nonneg (fun _ => sq_nonneg _)
    rw [h] at hn
    simp only [Real.norm_eq_abs, sq_abs] at hn
    change 0 ≤ (∫ γ, d γ ^ 2 ∂μ₀) - (∫ γ, d γ ∂μ₀)^2 at hn
    exact sub_nonneg.mp hn
  exact le_of_sq_le_sq (hs.trans hB) (by positivity)

/-- Label-dependent matrix times parameter response, averaged under the real
initial depth marginal. This is the exact regularity gate for the C/D
Riemann errors (254), (257e); no uniform bound on labels is assumed. -/
theorem samePathResponseReadout_depthDifference
    (K : Depth × Θ → Θ →L[ℝ] E) (q : Depth × Θ → Θ)
    (hf : StronglyMeasurable (fun x => K x (q x)))
    {BK BQ LK Ls La C : ℝ}
    (hBK : 0 ≤ BK) (hBQ : 0 ≤ BQ) (hLK : 0 ≤ LK) (hLa : 0 ≤ La)
    (hC : 0 ≤ C) (hK : ∀ x, ‖K x‖ ≤ BK) (hq : ∀ x, ‖q x‖ ≤ BQ)
    (hKd : ∀ (r s : Depth) (a b : Θ),
      ‖K (s,b)-K (r,a)‖ ≤ LK*(|(r : ℝ)-(s : ℝ)|+dist a b))
    (hqd : ∀ (r s : Depth) (a b : Θ),
      ‖q (s,b)-q (r,a)‖ ≤ Ls*|(r : ℝ)-(s : ℝ)|+La*dist a b)
    (r s : Depth)
    (hMom : (∫⁻ γ, ENNReal.ofReal (‖γ r-γ s‖^2) ∂μ₀) ≤
      ENNReal.ofReal (C*|(r : ℝ)-(s : ℝ)|^2)) :
    ‖(∫ a, K (s,a) (q (s,a)) ∂depthMarginal μ₀ s) -
        (∫ a, K (r,a) (q (r,a)) ∂depthMarginal μ₀ r)‖ ≤
      (BK*Ls+ BQ*LK +(BK*La+BQ*LK)*Real.sqrt C)*|(r : ℝ)-(s : ℝ)| := by
  let f (u : Depth) (γ : ParameterPath Θ) : E := K (u, γ u) (q (u,γ u))
  let d (γ : ParameterPath Θ) : ℝ := dist (γ r) (γ s)
  let h : ℝ := |(r : ℝ)-(s : ℝ)|
  have hi (u : Depth) : Integrable (f u) μ₀ := by
    apply (integrable_const (μ := μ₀) (BK*BQ)).mono'
      (hf.comp_measurable (measurable_const.prodMk (measurable_depthEval u))).aestronglyMeasurable
    refine ae_of_all _ fun γ => ?_
    exact ((K (u, γ u)).le_opNorm _).trans
      (mul_le_mul (hK _) (hq _) (norm_nonneg _) hBK)
  have hd := integral_samePathLabelDist_le μ₀ r s hC hMom
  rw [samePathResponseReadout_eq_marginal μ₀ _ hf,
    samePathResponseReadout_eq_marginal μ₀ _ hf,
    ← integral_sub (hi s) (hi r)]
  change ‖∫ γ, f s γ-f r γ ∂μ₀‖ ≤ _
  have hhbound : ∀ γ, ‖f s γ-f r γ‖ ≤ (BK*Ls+BQ*LK)*h+(BK*La+BQ*LK)*d γ := by
    intro γ
    have he : f s γ - f r γ =
        K (s,γ s) (q (s,γ s)-q (r,γ r)) +
        (K (s,γ s)-K (r,γ r)) (q (r,γ r)) := by
      simp only [f, map_sub, ContinuousLinearMap.sub_apply]
      abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    have h₁ : ‖K (s,γ s) (q (s,γ s)-q (r,γ r))‖ ≤ BK*(Ls*h+La*d γ) :=
      ((K (s,γ s)).le_opNorm _).trans
        (mul_le_mul (hK _) (hqd r s (γ r) (γ s)) (norm_nonneg _) hBK)
    have h₂ : ‖(K (s,γ s)-K (r,γ r)) (q (r,γ r))‖ ≤ BQ*(LK*(h+d γ)) := by
      rw [mul_comm]
      exact ((K (s,γ s)-K (r,γ r)).le_opNorm _).trans
        (mul_le_mul (hKd r s (γ r) (γ s)) (hq _) (norm_nonneg _)
          (mul_nonneg hLK (add_nonneg (abs_nonneg _) dist_nonneg)))
    nlinarith only [h₁, h₂]
  have hiR : Integrable (fun γ => (BK*Ls+BQ*LK)*h+(BK*La+BQ*LK)*d γ) μ₀ :=
    (integrable_const _).add (hd.1.const_mul _)
  refine (norm_integral_le_of_norm_le hiR (ae_of_all _ hhbound)).trans ?_
  rw [integral_add (integrable_const _) (hd.1.const_mul _), integral_const,
    integral_const_mul, probReal_univ, one_smul]
  have hn : 0 ≤ BK*La+BQ*LK := by positivity
  change (BK*Ls+BQ*LK)*h+(BK*La+BQ*LK)*(∫ γ, d γ ∂μ₀) ≤
    (BK*Ls+BQ*LK+(BK*La+BQ*LK)*Real.sqrt C)*h
  have hb := mul_le_mul_of_nonneg_left hd.2 hn
  change (BK*La+BQ*LK)*(∫ γ, d γ ∂μ₀) ≤ _ at hb
  linarith

end CompositionalNetwork.CLT
