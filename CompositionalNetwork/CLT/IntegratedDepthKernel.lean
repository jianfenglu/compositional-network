module

public import CompositionalNetwork.CLT.DepthBackward
public import CompositionalNetwork.CLT.L2Kernel
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Integrated L² kernels in the original depth variable

The operators consume an entire L² depth–label class. The square-root
depth modulus accounts for arbitrary unbounded L² sections.
-/

public section

namespace CompositionalNetwork.CLT

open Set MeasureTheory Filter
open scoped ENNReal

variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- Sharp restricted Cauchy–Schwarz for the true vector Bochner integral. -/
theorem norm_setIntegral_l2_le (u : Lp E 2 ν) (S : Set Ω) :
    ‖∫ x in S, u x ∂ν‖ ≤ ‖u‖ * Real.sqrt (ν S).toReal := by
  let μ := ν.restrict S
  have hU : AEStronglyMeasurable (fun x => u x) μ :=
    (Lp.memLp u).aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) hU
  have h1 : (1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  rw [h1, Measure.restrict_apply_univ] at h
  have hmono : eLpNorm (fun x => u x) 2 μ ≤ eLpNorm (fun x => u x) 2 ν :=
    eLpNorm_restrict_le _ _ _ _
  have hbound := h.trans (mul_le_mul_left hmono (ν S ^ (1 / 2 : ℝ)))
  have hn : eLpNorm (fun x => u x) 2 ν ≠ ⊤ := (Lp.memLp u).2.ne
  have hS : ν S ≠ ⊤ := measure_ne_top ν S
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hn (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hS)) hbound
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] at ht
  rw [← Lp.norm_def] at ht
  refine (norm_integral_le_lintegral_norm (μ := μ) (fun x => u x)).trans ?_
  simpa only [ofReal_norm_eq_enorm, eLpNorm_one_eq_lintegral_enorm] using ht

/-- The positive depth slice; the left endpoint has zero mass in the actual
uniform-depth law, so no atom is inserted at zero. -/
@[expose] def depthPrefix (d : Ω → ℝ) (s : ℝ) : Set Ω := d ⁻¹' Ioc 0 s

private theorem measurableSet_depthPrefix {d : Ω → ℝ} (hd : Measurable d) (s : ℝ) :
    MeasurableSet (depthPrefix d s) :=
  measurableSet_Ioc.preimage hd

omit [MeasurableSpace Ω] in
private theorem depthPrefix_mono (d : Ω → ℝ) {s t : ℝ} (h : s ≤ t) :
    depthPrefix d s ⊆ depthPrefix d t :=
  fun _ ⟨hu, hv⟩ => ⟨hu, hv.trans h⟩

omit [MeasurableSpace Ω] in
private theorem depthPrefix_diff (d : Ω → ℝ) {s t : ℝ} (hs : 0 ≤ s) :
    depthPrefix d t \ depthPrefix d s = d ⁻¹' Ioc s t := by
  ext x
  simp only [depthPrefix, mem_diff, mem_preimage, mem_Ioc]
  constructor
  · rintro ⟨⟨ha, hb⟩, hno⟩
    exact ⟨lt_of_not_ge (fun hc => hno ⟨ha, hc⟩), hb⟩
  · rintro ⟨ha, hb⟩
    exact ⟨⟨hs.trans_lt ha, hb⟩, fun h => (not_le_of_gt ha) h.2⟩

private theorem norm_depthIntegral_sub_le_of_le (d : Ω → ℝ) (hd : Measurable d)
    (hdiff : ∀ s t : ResponseDepth, (s : ℝ) ≤ t → ν (d ⁻¹' Ioc (s : ℝ) t) ≤ ENNReal.ofReal (t - s))
    (u : Lp E 2 ν) (s t : ResponseDepth) (hst : (s : ℝ) ≤ t) :
    ‖(∫ x in depthPrefix d t, u x ∂ν) - (∫ x in depthPrefix d s, u x ∂ν)‖
      ≤ ‖u‖ * Real.sqrt ((t : ℝ) - s) := by
  have hu := (Lp.memLp u).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  rw [← integral_diff (measurableSet_depthPrefix hd s) hu.integrableOn (depthPrefix_mono d hst),
    depthPrefix_diff d s.property.1]
  apply (norm_setIntegral_l2_le u _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg u)
  apply Real.sqrt_le_sqrt
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdiff s t hst)).trans_eq
    (ENNReal.toReal_ofReal (sub_nonneg.mpr hst))

theorem norm_depthIntegral_sub_le (d : Ω → ℝ) (hd : Measurable d)
    (hdiff : ∀ s t : ResponseDepth, (s : ℝ) ≤ t → ν (d ⁻¹' Ioc (s : ℝ) t) ≤ ENNReal.ofReal (t - s))
    (u : Lp E 2 ν) (s t : ResponseDepth) :
    ‖(∫ x in depthPrefix d s, u x ∂ν) - (∫ x in depthPrefix d t, u x ∂ν)‖
      ≤ ‖u‖ * Real.sqrt |(s : ℝ) - t| := by
  rcases le_total (s : ℝ) t with hst | hts
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact norm_depthIntegral_sub_le_of_le d hd hdiff u s t hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
    exact norm_depthIntegral_sub_le_of_le d hd hdiff u t s hts

private theorem continuous_depthIntegral (d : Ω → ℝ) (hd : Measurable d)
    (hdiff : ∀ s t : ResponseDepth, (s : ℝ) ≤ t → ν (d ⁻¹' Ioc (s : ℝ) t) ≤ ENNReal.ofReal (t - s))
    (u : Lp E 2 ν) :
    Continuous (fun s : ResponseDepth => ∫ x in depthPrefix d s, u x ∂ν) := by
  rw [Metric.continuous_iff]
  intro s ε hε
  let a : ℝ := ε / (‖u‖ + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨a ^ 2, by positivity, ?_⟩
  intro t ht
  change dist (t : ℝ) (s : ℝ) < a ^ 2 at ht
  rw [Real.dist_eq] at ht
  rw [dist_eq_norm]
  refine (norm_depthIntegral_sub_le d hd hdiff u t s).trans_lt ?_
  have hs : Real.sqrt |(t : ℝ) - s| < a := by
    have hh := Real.sqrt_lt_sqrt (abs_nonneg ((t : ℝ) - s)) ht
    rwa [Real.sqrt_sq ha.le] at hh
  calc
    ‖u‖ * Real.sqrt |(t : ℝ) - s| ≤ ‖u‖ * a :=
      mul_le_mul_of_nonneg_left hs.le (norm_nonneg _)
    _ < (‖u‖ + 1) * a := mul_lt_mul_of_pos_right (by linarith) ha
    _ = ε := by dsimp [a]; field_simp

/-- The genuine continuous depth profile obtained by cumulative integration
of arbitrary L² data; its norm is at most one. -/
noncomputable def depthIntegralCLM (d : Ω → ℝ) (hd : Measurable d)
    (hdiff : ∀ s t : ResponseDepth, (s : ℝ) ≤ t → ν (d ⁻¹' Ioc (s : ℝ) t) ≤ ENNReal.ofReal (t - s)) :
    Lp E 2 ν →L[ℝ] DepthResponse E :=
  let L : Lp E 2 ν →ₗ[ℝ] DepthResponse E :=
    { toFun := fun u => ⟨fun s => ∫ x in depthPrefix d s, u x ∂ν, continuous_depthIntegral d hd hdiff u⟩
      map_add' := fun u v => ContinuousMap.ext (fun s => by
        change (∫ x in depthPrefix d s, (u + v) x ∂ν) =
          (∫ x in depthPrefix d s, u x ∂ν) + (∫ x in depthPrefix d s, v x ∂ν)
        rw [integral_congr_ae ((Lp.coeFn_add u v).filter_mono (ae_mono Measure.restrict_le_self))]
        exact integral_add
          ((Lp.memLp u).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrableOn
          ((Lp.memLp v).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrableOn)
      map_smul' := fun c u => ContinuousMap.ext (fun s => by
        change (∫ x in depthPrefix d s, (c • u) x ∂ν) =
          c • (∫ x in depthPrefix d s, u x ∂ν)
        rw [integral_congr_ae ((Lp.coeFn_smul c u).filter_mono (ae_mono Measure.restrict_le_self))]
        exact integral_smul c _) }
  L.mkContinuous 1 (by
    intro u
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg u)).mpr
    intro s
    change ‖∫ x in depthPrefix d s, u x ∂ν‖ ≤ ‖u‖
    refine (norm_setIntegral_l2_le u _).trans ?_
    have hs : (ν (depthPrefix d s)).toReal ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := ν))).trans_eq ENNReal.toReal_one
    exact mul_le_of_le_one_right (norm_nonneg _)
      ((Real.sqrt_le_sqrt hs).trans_eq Real.sqrt_one))

@[simp] theorem depthIntegralCLM_apply (d : Ω → ℝ) (hd : Measurable d)
    (hdiff : ∀ s t : ResponseDepth, (s : ℝ) ≤ t → ν (d ⁻¹' Ioc (s : ℝ) t) ≤ ENNReal.ofReal (t - s))
    (u : Lp E 2 ν) (s : ResponseDepth) :
    depthIntegralCLM d hd hdiff u s = ∫ x in depthPrefix d s, u x ∂ν := by
  unfold depthIntegralCLM
  rfl

theorem norm_depthIntegralCLM_le (d : Ω → ℝ) (hd : Measurable d)
    (hdiff : ∀ s t : ResponseDepth, (s : ℝ) ≤ t → ν (d ⁻¹' Ioc (s : ℝ) t) ≤ ENNReal.ofReal (t - s)) :
    ‖(depthIntegralCLM d hd hdiff : Lp E 2 ν →L[ℝ] DepthResponse E)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg u)).mpr
  intro s
  rw [depthIntegralCLM_apply]
  refine (norm_setIntegral_l2_le u _).trans ?_
  have hs : (ν (depthPrefix d s)).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := ν))).trans_eq ENNReal.toReal_one
  exact mul_le_of_le_one_right (norm_nonneg _)
    ((Real.sqrt_le_sqrt hs).trans_eq Real.sqrt_one)

end CompositionalNetwork.CLT
