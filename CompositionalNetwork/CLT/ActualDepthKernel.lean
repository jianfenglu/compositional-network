module

public import CompositionalNetwork.CLT.InitialDepthLaw
public import CompositionalNetwork.CLT.IntegratedDepthKernel

/-!
# Integrated parameter-to-state coefficients on the actual depth-label law

The Bochner integral over a depth window is taken against the actual
measure appearing in the manuscript, not a product law of independently
drawn depth labels. The first estimate controls all Hilbert classes.
-/

public section

namespace CompositionalNetwork.CLT

open Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {Θ E : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable abbrev InitialParameterHilbert (μ₀ : Measure (ParameterPath Θ)) :=
  Lp Θ 2 (initialDepthLabelLaw μ₀)

variable (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]

/-- Actual Hilbert-to-depth integrated kernel for the forward equation. -/
noncomputable def initialPrefixKernel (K : ResponseDepth × Θ → Θ →L[ℝ] E)
    (hK : AEStronglyMeasurable K (initialDepthLabelLaw μ₀)) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ᵐ x ∂initialDepthLabelLaw μ₀, ‖K x‖ ≤ B) :
    InitialParameterHilbert μ₀ →L[ℝ] DepthResponse E :=
  (depthIntegralCLM (ν := initialDepthLabelLaw μ₀) (fun p => (p.1 : ℝ))
    (measurable_subtype_coe.comp measurable_fst)
    (fun s t _ => (initialDepthLabelLaw_depth_window μ₀ s t).le)).comp
      (l2Kernel K hK hB₀ hB)

/-- The printed prefix integral, independent of the selected L² representative. -/
theorem initialPrefixKernel_apply (K : ResponseDepth × Θ → Θ →L[ℝ] E)
    (hK : AEStronglyMeasurable K (initialDepthLabelLaw μ₀)) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ᵐ x ∂initialDepthLabelLaw μ₀, ‖K x‖ ≤ B)
    (u : InitialParameterHilbert μ₀) (s : ResponseDepth) :
    initialPrefixKernel μ₀ K hK hB₀ hB u s =
      ∫ x in (fun p : ResponseDepth × Θ => (p.1 : ℝ)) ⁻¹' Ioc 0 (s : ℝ),
        K x (u x) ∂initialDepthLabelLaw μ₀ := by
  unfold initialPrefixKernel
  rw [ContinuousLinearMap.comp_apply, depthIntegralCLM_apply]
  apply integral_congr_ae
  exact (l2Kernel_ae_apply K hK hB₀ hB u).filter_mono (ae_mono Measure.restrict_le_self)

theorem norm_initialPrefixKernel_le (K : ResponseDepth × Θ → Θ →L[ℝ] E)
    (hK : AEStronglyMeasurable K (initialDepthLabelLaw μ₀)) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ᵐ x ∂initialDepthLabelLaw μ₀, ‖K x‖ ≤ B) :
    ‖initialPrefixKernel μ₀ K hK hB₀ hB‖ ≤ B := by
  unfold initialPrefixKernel
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc
    _ ≤ 1 * B := mul_le_mul (norm_depthIntegralCLM_le _ _ _)
      (norm_l2Kernel_le K hK hB₀ hB) (norm_nonneg _) zero_le_one
    _ = B := one_mul B

theorem norm_initialPrefixKernel_sub_le (K L : ResponseDepth × Θ → Θ →L[ℝ] E)
    (hK : AEStronglyMeasurable K (initialDepthLabelLaw μ₀))
    (hL : AEStronglyMeasurable L (initialDepthLabelLaw μ₀)) {BK BL D : ℝ}
    (hBK₀ : 0 ≤ BK) (hBL₀ : 0 ≤ BL) (hD₀ : 0 ≤ D)
    (hBK : ∀ᵐ x ∂initialDepthLabelLaw μ₀, ‖K x‖ ≤ BK)
    (hBL : ∀ᵐ x ∂initialDepthLabelLaw μ₀, ‖L x‖ ≤ BL)
    (hD : ∀ᵐ x ∂initialDepthLabelLaw μ₀, ‖K x - L x‖ ≤ D) :
    ‖initialPrefixKernel μ₀ K hK hBK₀ hBK - initialPrefixKernel μ₀ L hL hBL₀ hBL‖ ≤ D := by
  unfold initialPrefixKernel
  rw [← ContinuousLinearMap.comp_sub]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc
    _ ≤ 1 * D := mul_le_mul (norm_depthIntegralCLM_le _ _ _)
      (norm_l2Kernel_sub_le K L hK hL hBK₀ hBL₀ hD₀ hBK hBL hD)
        (norm_nonneg _) zero_le_one
    _ = D := one_mul D

/-- A norm-Lipschitz family of raw depth/label kernels gives the precise
norm continuity of the integrated coefficient required in (47a). -/
theorem lipschitz_initialPrefixKernel {T : ℝ}
    (K : Icc (0 : ℝ) T → ResponseDepth × Θ → Θ →L[ℝ] E)
    (hK : ∀ t, AEStronglyMeasurable (K t) (initialDepthLabelLaw μ₀)) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ t, ∀ᵐ x ∂initialDepthLabelLaw μ₀, ‖K t x‖ ≤ B) (D : ℝ≥0)
    (hD : ∀ t u, ∀ᵐ x ∂initialDepthLabelLaw μ₀, ‖K t x - K u x‖ ≤ (D : ℝ) * |(t : ℝ) - u|) :
    LipschitzWith D (fun t => initialPrefixKernel μ₀ (K t) (hK t) hB₀ (hB t)) := by
  apply LipschitzWith.of_dist_le_mul (f := fun t => initialPrefixKernel μ₀ (K t) (hK t) hB₀ (hB t))
  intro t u
  rw [dist_eq_norm (initialPrefixKernel μ₀ (K t) (hK t) hB₀ (hB t))]
  change _ ≤ (D : ℝ) * dist (t : ℝ) (u : ℝ)
  rw [Real.dist_eq]
  exact norm_initialPrefixKernel_sub_le μ₀ (K t) (K u) (hK t) (hK u) hB₀ hB₀
    (mul_nonneg D.coe_nonneg (abs_nonneg _)) (hB t) (hB u) (hD t u)

end CompositionalNetwork.CLT
