import CompositionalNetwork.CLT.BoundedResponseDepthWindow

/-! The exact real-depth Riemann primitive of the paper's joint label law.
Its outer Lebesgue integral uses the actual varying depth marginals. -/
namespace CompositionalNetwork.CLT
open MeasureTheory Set
open scoped Interval ENNReal

variable {Θ E : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_initialDepthVolume_window (f : Depth → E) (hf : StronglyMeasurable f)
    (s t : Depth) (hst : s ≤ t) :
    (∫ u in ((↑) : Depth → ℝ) ⁻¹' Ioc (s : ℝ) (t : ℝ), f u ∂initialDepthVolume) =
      ∫ u in (s : ℝ)..(t : ℝ), f (continuumTimeClamp zero_le_one u) := by
  let U : Set Depth := ((↑) : Depth → ℝ) ⁻¹' Ioc (s : ℝ) (t : ℝ)
  let c := continuumTimeClamp zero_le_one
  have hU : MeasurableSet U := measurableSet_Ioc.preimage measurable_subtype_coe
  have hc : Measurable c := (continuous_continuumTimeClamp zero_le_one).measurable
  change (∫ u, f u ∂(initialDepthVolume.restrict U)) = _
  rw [initialDepthVolume, Measure.restrict_map hc hU]
  rw [integral_map (hc.aemeasurable) hf.aestronglyMeasurable]
  rw [Measure.restrict_restrict (hU.preimage hc), intervalIntegral.integral_of_le hst]
  have heq : c ⁻¹' U ∩ Icc (0 : ℝ) 1 = Ioc (s : ℝ) (t : ℝ) := by
    ext r
    constructor
    · rintro ⟨hr,hi⟩
      exact (coe_continuumTimeClamp zero_le_one hi) ▸ hr
    · intro hr
      have hi : r ∈ Icc (0 : ℝ) 1 := ⟨s.property.1.trans hr.1.le, hr.2.trans t.property.2⟩
      refine ⟨?_,hi⟩
      change (continuumTimeClamp zero_le_one r : ℝ) ∈ Ioc (s : ℝ) (t : ℝ)
      rwa [coe_continuumTimeClamp zero_le_one hi]
  rw [heq]

omit [NormedSpace ℝ Θ] in
/-- Exact disintegration of every C/D window into a depth primitive of its
original single-depth expectation. The hypothesis on that expectation is
immediately supplied by its proven same-path depth Lipschitz bound. -/
theorem integral_initialDepthLabelWindow (μ₀ : Measure (ParameterPath Θ))
    [IsProbabilityMeasure μ₀] (f : Depth × Θ → E)
    (hf : StronglyMeasurable f) (hfi : Integrable f (initialDepthLabelLaw μ₀))
    (hg : StronglyMeasurable (fun d => ∫ a, f (d,a) ∂depthMarginal μ₀ d))
    (s t : Depth) (hst : s ≤ t) :
    (∫ x in nativeDepthWindow (Θ := Θ) s t, f x ∂initialDepthLabelLaw μ₀) =
      ∫ u in (s : ℝ)..(t : ℝ), ∫ a,
        f (continuumTimeClamp zero_le_one u,a)
          ∂depthMarginal μ₀ (continuumTimeClamp zero_le_one u) := by
  let U : Set Depth := ((↑) : Depth → ℝ) ⁻¹' Ioc (s : ℝ) (t : ℝ)
  let W := nativeDepthWindow (Θ := Θ) s t
  let g (d : Depth) := ∫ a, f (d,a) ∂depthMarginal μ₀ d
  have hU : MeasurableSet U := measurableSet_Ioc.preimage measurable_subtype_coe
  have hW : MeasurableSet W := hU.preimage measurable_fst
  calc
    _ = ∫ x, W.indicator f x ∂initialDepthLabelLaw μ₀ :=
      (integral_indicator hW).symm
    _ = ∫ d, ∫ a, W.indicator f (d,a) ∂depthMarginal μ₀ d ∂initialDepthVolume :=
      integral_initialDepthLabelLaw μ₀ _ (hf.indicator hW) (hfi.indicator hW)
    _ = ∫ d, U.indicator g d ∂initialDepthVolume := by
      apply integral_congr_ae
      refine ae_of_all _ fun d => ?_
      by_cases hd : d ∈ U
      · rw [Set.indicator_of_mem hd]
        apply integral_congr_ae
        exact ae_of_all _ fun a => Set.indicator_of_mem (show (d,a) ∈ W from hd) f
      · rw [Set.indicator_of_notMem hd]
        have he : (fun a => W.indicator f (d,a)) = 0 := funext fun a =>
          Set.indicator_of_notMem (show (d,a) ∉ W from hd) f
        change (∫ a, W.indicator f (d,a) ∂depthMarginal μ₀ d) = 0
        simp [he]
    _ = ∫ d in U, g d ∂initialDepthVolume := integral_indicator hU
    _ = _ := integral_initialDepthVolume_window g hg s t hst

end CompositionalNetwork.CLT
