module

public import CompositionalNetwork.CLT.PathOperator
public import CompositionalNetwork.CLT.DepthBackward
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Cross-space depth integrals, in particular the (B) suffix in (47b). -/

public section
namespace CompositionalNetwork.CLT

open Set MeasureTheory

variable {Ω E F : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem norm_pathOperator_sub_le (a b : C(Ω, E →L[ℝ] F)) :
    ‖pathOperator a - pathOperator b‖ ≤ ‖a - b‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (a - b))
  intro g
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg (a - b)) (norm_nonneg g))).mpr
  intro s
  simp only [ContinuousLinearMap.sub_apply, ContinuousMap.sub_apply, pathOperator_apply]
  change ‖(a s - b s) (g s)‖ ≤ _
  refine ((a s - b s).le_opNorm (g s)).trans ?_
  exact mul_le_mul (ContinuousMap.norm_coe_le_norm (a - b) s) (ContinuousMap.norm_coe_le_norm g s)
    (norm_nonneg _) (norm_nonneg (a - b))

theorem continuous_pathOperator {X : Type*} [TopologicalSpace X] (a : C(X, C(Ω, E →L[ℝ] F))) :
    Continuous (fun x => pathOperator (a x)) := by
  have h : LipschitzWith 1 (pathOperator : C(Ω, E →L[ℝ] F) → (C(Ω, E) →L[ℝ] C(Ω, F))) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [NNReal.coe_one, one_mul, dist_eq_norm (pathOperator a), dist_eq_norm a]
    exact norm_pathOperator_sub_le a b
  exact h.continuous.comp a.continuous

/-- Literal right-to-left Bochner primitive of a depth family. -/
noncomputable def depthSuffixPrimitive : DepthResponse E →L[ℝ] DepthResponse E :=
  let R : DepthResponse E →L[ℝ] DepthResponse E :=
    ((ContinuousLinearMap.const ℝ ResponseDepth).comp
      (ContinuousMap.evalCLM (R := ℝ) responseDepthOne)) - ContinuousLinearMap.id ℝ _
  R.comp (responsePrimitive zero_le_one)

theorem depthSuffixPrimitive_apply (g : DepthResponse E) (s : ResponseDepth) :
    depthSuffixPrimitive g s = ∫ r in (s : ℝ)..1, g (continuumTimeClamp zero_le_one r) := by
  have hg := g.continuous.comp (continuous_continuumTimeClamp zero_le_one)
  unfold depthSuffixPrimitive
  change responsePrimitive zero_le_one g responseDepthOne -
    responsePrimitive zero_le_one g s = _
  simp only [responsePrimitive_apply, responseDepthOne]
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg.intervalIntegrable 0 (s : ℝ)) (hg.intervalIntegrable (s : ℝ) 1)
  exact (sub_eq_iff_eq_add).mpr (h.symm.trans (add_comm _ _))

/-- Depth-integrated cross-space operator used for B. -/
noncomputable def suffixDepthReadout (a : DepthResponse (E →L[ℝ] F)) :
    DepthResponse E →L[ℝ] DepthResponse F :=
  depthSuffixPrimitive.comp (pathOperator a)

theorem suffixDepthReadout_apply (a : DepthResponse (E →L[ℝ] F)) (g : DepthResponse E)
    (s : ResponseDepth) : suffixDepthReadout a g s = ∫ r in (s : ℝ)..1,
      a (continuumTimeClamp zero_le_one r) (g (continuumTimeClamp zero_le_one r)) := by
  simp only [suffixDepthReadout, ContinuousLinearMap.comp_apply, depthSuffixPrimitive_apply, pathOperator_apply]

theorem continuous_suffixDepthReadout {T : ℝ} (a : ResponsePath T (DepthResponse (E →L[ℝ] F))) :
    Continuous (fun t => suffixDepthReadout (a t)) := by
  exact continuous_const.clm_comp (continuous_pathOperator a)

end CompositionalNetwork.CLT
