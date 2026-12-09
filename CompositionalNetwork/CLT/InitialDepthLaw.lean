module

public import CompositionalNetwork.CLT.DepthBackward
public import CompositionalNetwork.Continuum
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The actual initial depth–label probability law in (26), with literal depth
Lebesgue mass and the same random full path used at every depth. -/

public section

namespace CompositionalNetwork.CLT

open Set MeasureTheory
open scoped ENNReal

/-- Lebesgue probability measure on the initial unit depth interval. -/
noncomputable def initialDepthVolume : Measure ResponseDepth :=
  ((volume : Measure ℝ).restrict (Icc 0 1)).map (continuumTimeClamp zero_le_one)

instance : IsProbabilityMeasure initialDepthVolume := by
  refine ⟨?_⟩
  rw [initialDepthVolume, Measure.map_apply (continuous_continuumTimeClamp zero_le_one).measurable
    MeasurableSet.univ]
  simp [Real.volume_Icc]

theorem initialDepthVolume_subinterval (s t : ResponseDepth) :
    initialDepthVolume (((↑) : ResponseDepth → ℝ) ⁻¹' Ioc (s : ℝ) t) =
      ENNReal.ofReal ((t : ℝ) - s) := by
  rw [initialDepthVolume, Measure.map_apply (continuous_continuumTimeClamp zero_le_one).measurable
    (measurableSet_Ioc.preimage measurable_subtype_coe)]
  have hm : MeasurableSet (continuumTimeClamp zero_le_one ⁻¹'
      (((↑) : ResponseDepth → ℝ) ⁻¹' Ioc (s : ℝ) t)) :=
    (measurableSet_Ioc.preimage measurable_subtype_coe).preimage
      (continuous_continuumTimeClamp zero_le_one).measurable
  rw [Measure.restrict_apply hm]
  have heq : continuumTimeClamp zero_le_one ⁻¹'
      (((↑) : ResponseDepth → ℝ) ⁻¹' Ioc (s : ℝ) t) ∩ Icc (0 : ℝ) 1 =
        Ioc (s : ℝ) t := by
    ext r
    constructor
    · rintro ⟨hr, hs⟩
      exact (coe_continuumTimeClamp zero_le_one hs) ▸ hr
    · intro hr
      have hrt : r ∈ Icc (0 : ℝ) 1 := ⟨s.property.1.trans hr.1.le, hr.2.trans t.property.2⟩
      refine ⟨?_, hrt⟩
      change (continuumTimeClamp zero_le_one r : ℝ) ∈ Ioc (s : ℝ) t
      rwa [coe_continuumTimeClamp zero_le_one hrt]
  rw [heq, Real.volume_Ioc]

section Labels

variable {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]

def initialDepthLabelEval (q : ResponseDepth × ParameterPath Θ) : ResponseDepth × Θ :=
  (q.1, q.2 q.1)

omit [MeasurableSpace Θ] [BorelSpace Θ] in
theorem continuous_initialDepthLabelEval : Continuous (initialDepthLabelEval (Θ := Θ)) :=
  continuous_fst.prodMk (continuous_eval.comp (continuous_snd.prodMk continuous_fst))

/-- (26) uses the joint distribution on the actual depth and its label,
not independent path samples at different depths. -/
noncomputable def initialDepthLabelLaw (μ₀ : Measure (ParameterPath Θ)) : Measure (ResponseDepth × Θ) :=
  (initialDepthVolume.prod μ₀).map initialDepthLabelEval

variable (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]

instance : IsProbabilityMeasure (initialDepthLabelLaw μ₀) :=
  Measure.isProbabilityMeasure_map (continuous_initialDepthLabelEval (Θ := Θ)).measurable.aemeasurable

theorem initialDepthLabelLaw_fst : (initialDepthLabelLaw μ₀).map Prod.fst = initialDepthVolume := by
  rw [initialDepthLabelLaw, Measure.map_map measurable_fst continuous_initialDepthLabelEval.measurable]
  change (initialDepthVolume.prod μ₀).map Prod.fst = initialDepthVolume
  exact (measurePreserving_fst (μ := initialDepthVolume) (ν := μ₀)).map_eq

theorem initialDepthLabelLaw_depth_window (s t : ResponseDepth) :
    initialDepthLabelLaw μ₀ ((fun p : ResponseDepth × Θ => (p.1 : ℝ)) ⁻¹' Ioc (s : ℝ) t) =
      ENNReal.ofReal ((t : ℝ) - s) := by
  have hs := Measure.map_apply (μ := initialDepthLabelLaw μ₀) measurable_fst
    (s := (((↑) : ResponseDepth → ℝ) ⁻¹' Ioc (s : ℝ) (t : ℝ)))
    (measurableSet_Ioc.preimage (measurable_subtype_coe : Measurable ((↑) : ResponseDepth → ℝ)))
  rw [initialDepthLabelLaw_fst] at hs
  exact hs.symm.trans (initialDepthVolume_subinterval s t)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fubini disintegration of the concrete joint law into the paper's
`ds μ⁰_s(da)` form, as an equality of Bochner integrals. -/
theorem integral_initialDepthLabelLaw (f : ResponseDepth × Θ → E)
    (hf : StronglyMeasurable f) (hi : Integrable f (initialDepthLabelLaw μ₀)) :
    ∫ p, f p ∂initialDepthLabelLaw μ₀ =
      ∫ s, ∫ a, f (s, a) ∂depthMarginal μ₀ s ∂initialDepthVolume := by
  let hE : Measurable (initialDepthLabelEval (Θ := Θ)) := continuous_initialDepthLabelEval.measurable
  rw [initialDepthLabelLaw, integral_map hE.aemeasurable hf.aestronglyMeasurable]
  have hprod : Integrable (fun x : ResponseDepth × ParameterPath Θ => f (initialDepthLabelEval x))
      (initialDepthVolume.prod μ₀) := hi.comp_measurable hE
  rw [integral_prod _ hprod]
  congr 1
  funext s
  change (∫ q : ParameterPath Θ, f (s, q s) ∂μ₀) =
    ∫ a, f (s, a) ∂μ₀.map (fun q : ParameterPath Θ => q s)
  exact (integral_map (measurable_depthEval s).aemeasurable
    (hf.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable).symm

end Labels

end CompositionalNetwork.CLT
