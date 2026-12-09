module

public import CompositionalNetwork.CLT.LinearVolterra
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The adjoint has a literal integral from the current depth to depth one. -/

public section

namespace CompositionalNetwork.CLT

open Set MeasureTheory

abbrev ResponseDepth := Icc (0 : ℝ) 1
abbrev DepthResponse (E : Type*) [TopologicalSpace E] := ResponsePath 1 E

def responseDepthZero : ResponseDepth := ⟨0, le_rfl, zero_le_one⟩
@[expose] def responseDepthOne : ResponseDepth := ⟨1, zero_le_one, le_rfl⟩

def responseDepthReverse (s : ResponseDepth) : ResponseDepth :=
  ⟨1 - s.val, sub_nonneg.mpr s.property.2, sub_le_self _ s.property.1⟩

@[simp] theorem responseDepthReverse_reverse (s : ResponseDepth) :
    responseDepthReverse (responseDepthReverse s) = s :=
  Subtype.ext (by simp [responseDepthReverse])

theorem continuous_responseDepthReverse : Continuous responseDepthReverse :=
  (continuous_const.sub continuous_subtype_val).subtype_mk _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Reversal is a bounded linear transformation of genuine depth paths. -/
noncomputable def depthReverseCLM : DepthResponse E →L[ℝ] DepthResponse E :=
  let f : DepthResponse E →ₗ[ℝ] DepthResponse E :=
    { toFun := fun u => u.comp ⟨responseDepthReverse, continuous_responseDepthReverse⟩
      map_add' := fun _ _ => ContinuousMap.ext fun _ => rfl
      map_smul' := fun _ _ => ContinuousMap.ext fun _ => rfl }
  f.mkContinuous 1 (by
    intro u
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg u)).mpr
      (fun s => ContinuousMap.norm_coe_le_norm u (responseDepthReverse s)))

@[simp] theorem depthReverseCLM_apply (u : DepthResponse E) (s : ResponseDepth) :
    depthReverseCLM u s = u (responseDepthReverse s) := by
  unfold depthReverseCLM
  rfl

@[simp] theorem depthReverseCLM_reverse (u : DepthResponse E) :
    depthReverseCLM (depthReverseCLM u) = u := by
  ext s
  simp

/-- In the ambient reflected integral the clamped depth agrees with physical reflection. -/
private theorem responseDepthReverse_clamp_eq (s : ResponseDepth) (r : ℝ)
    (hr : r ∈ uIcc (0 : ℝ) (responseDepthReverse s : ℝ)) :
    responseDepthReverse (continuumTimeClamp zero_le_one r) =
      continuumTimeClamp zero_le_one (1 - r) := by
  have hsr := (responseDepthReverse s).property
  rw [uIcc_of_le hsr.1] at hr
  have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans hsr.2⟩
  have hrev : 1 - r ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hr'.2, sub_le_self 1 hr'.1⟩
  apply Subtype.ext
  simp only [responseDepthReverse, coe_continuumTimeClamp zero_le_one hr',
    coe_continuumTimeClamp zero_le_one hrev]

/-- The physical, backwards cumulative term, as a continuous depth path. -/
noncomputable def backwardVolterraIntegral (a : DepthResponse (E →L[ℝ] E))
    (g : DepthResponse E) : DepthResponse E :=
  depthReverseCLM (volterraIntegral zero_le_one (depthReverseCLM a) (depthReverseCLM g))

@[simp] theorem backwardVolterraIntegral_apply (a : DepthResponse (E →L[ℝ] E))
    (g : DepthResponse E) (s : ResponseDepth) :
    backwardVolterraIntegral a g s = ∫ r in (s : ℝ)..1,
      a (continuumTimeClamp zero_le_one r) (g (continuumTimeClamp zero_le_one r)) := by
  rw [backwardVolterraIntegral, depthReverseCLM_apply, volterraIntegral_apply]
  simp only [depthReverseCLM_apply]
  calc
    _ = ∫ r in 0..(responseDepthReverse s : ℝ),
        a (continuumTimeClamp zero_le_one (1 - r))
          (g (continuumTimeClamp zero_le_one (1 - r))) := by
      apply intervalIntegral.integral_congr
      intro r hr
      exact congrArg (fun x : ResponseDepth => a x (g x)) (responseDepthReverse_clamp_eq s r hr)
    _ = _ := by
      simpa [responseDepthReverse] using
        (intervalIntegral.integral_comp_sub_left (a := 0) (b := (responseDepthReverse s : ℝ))
          (fun r : ℝ => a (continuumTimeClamp zero_le_one r) (g (continuumTimeClamp zero_le_one r))) 1)

theorem backwardVolterraIntegral_reverse (a : DepthResponse (E →L[ℝ] E))
    (g : DepthResponse E) :
    depthReverseCLM (backwardVolterraIntegral a g) =
      volterraIntegral zero_le_one (depthReverseCLM a) (depthReverseCLM g) := by
  unfold backwardVolterraIntegral
  rw [depthReverseCLM_reverse]

section Complete
variable [CompleteSpace E]

/-- The backwards linear Volterra solver takes the same actual forcing
as the original adjoint equation, without any reversed-depth input requirements. -/
noncomputable def backwardResponse (a : DepthResponse (E →L[ℝ] E)) :
    DepthResponse E →L[ℝ] DepthResponse E :=
  depthReverseCLM.comp ((linearResponse zero_le_one (depthReverseCLM a)).comp depthReverseCLM)

theorem backwardResponse_eq (a : DepthResponse (E →L[ℝ] E)) (w : DepthResponse E) :
    w + backwardVolterraIntegral a (backwardResponse a w) = backwardResponse a w := by
  unfold backwardResponse backwardVolterraIntegral
  simp only [ContinuousLinearMap.comp_apply, depthReverseCLM_reverse]
  have h := congrArg (⇑(depthReverseCLM (E := E)))
    (linearResponse_eq zero_le_one (depthReverseCLM a) (depthReverseCLM w))
  simpa only [map_add, depthReverseCLM_reverse] using h

theorem backwardResponse_unique (a : DepthResponse (E →L[ℝ] E)) {w g : DepthResponse E}
    (hg : w + backwardVolterraIntegral a g = g) :
    g = backwardResponse a w := by
  have hh := congrArg (⇑(depthReverseCLM (E := E))) hg
  rw [map_add, backwardVolterraIntegral_reverse] at hh
  have h := congrArg (⇑(depthReverseCLM (E := E)))
    (linearResponse_unique zero_le_one (depthReverseCLM a) hh)
  simpa only [depthReverseCLM_reverse, backwardResponse, ContinuousLinearMap.comp_apply] using h

theorem continuous_backwardResponse {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (a : C(X, DepthResponse (E →L[ℝ] E))) :
    Continuous (fun x => backwardResponse (a x)) := by
  unfold backwardResponse
  exact continuous_const.clm_comp
    ((continuous_linearResponse zero_le_one (⟨fun x => depthReverseCLM (a x),
      depthReverseCLM.continuous.comp a.continuous⟩ :
        C(X, DepthResponse (E →L[ℝ] E)))).clm_comp continuous_const)

end Complete

end CompositionalNetwork.CLT
