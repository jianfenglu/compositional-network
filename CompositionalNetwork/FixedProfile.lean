module

public import CompositionalNetwork.Continuum
public import CompositionalNetwork.DepthFlow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Continuum depth equations for a fixed path law

Existence and uniqueness of (6) and (7) and the pointwise exponential
bounds, for a prescribed path law. The self-consistent training-time
fixed point (9) is separate.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal

namespace CompositionalNetwork

variable {X Z Θ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [SecondCountableTopology Θ]

variable (φ : Z → Θ → Z)
  (hφ : ContDiff ℝ 1 (Function.uncurry φ))
  (μ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ]
  (K : ℝ≥0)
  (hDz : ∀ z a, ‖fderiv ℝ (fun w => φ w a) z‖ ≤ (K : ℝ))

omit [NormedSpace ℝ Θ] [IsProbabilityMeasure μ] in
private theorem measurable_from_parameter_eval {W : Type*} [NormedAddCommGroup W]
    (F : Θ → W) (hF : Continuous F) (s : Depth) :
    AEStronglyMeasurable (fun γ : ParameterPath Θ => F (γ s)) μ :=
  (hF.stronglyMeasurable.comp_measurable (measurable_depthEval s)).aestronglyMeasurable

include hφ hDz in
omit [CompleteSpace Z] [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] in
private theorem norm_residual_sub_le (x y : Z) (a : Θ) :
    ‖φ x a - φ y a‖ ≤ (K : ℝ) * ‖x - y‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ)
    (f := fun z => φ z a) (𝕜 := ℝ)
    (fun _ _ => (hφ.differentiable_one.comp
      (differentiable_id.prodMk (differentiable_const (c := a)))).differentiableAt)
    (fun z _ => hDz z a) convex_univ (mem_univ y) (mem_univ x)

variable (hzero : ∀ a, φ 0 a = 0)

include hφ hDz hzero in
omit [CompleteSpace Z] [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] in
private theorem norm_residual_le (x : Z) (a : Θ) :
    ‖φ x a‖ ≤ (K : ℝ) * ‖x‖ := by
  simpa only [hzero a, sub_zero] using norm_residual_sub_le φ hφ K hDz x 0 a

include hφ hDz hzero in
omit [CompleteSpace Z] in
private theorem integrable_residual_eval (s : Depth) (x : Z) :
    Integrable (fun γ : ParameterPath Θ => φ x (γ s)) μ :=
  Integrable.of_bound
    (measurable_from_parameter_eval μ (φ x)
      (hφ.continuous.comp (continuous_const.prodMk continuous_id)) s)
    ((K : ℝ) * ‖x‖) (Eventually.of_forall (fun γ => norm_residual_le φ hφ K hDz hzero x (γ s)))

include hφ hDz hzero in
omit [CompleteSpace Z] in
private theorem continuous_averagedResidual_depth (x : Z) :
    Continuous (fun s : Depth => averagedResidual φ μ s x) := by
  apply continuous_of_dominated (bound := fun _ => (K : ℝ) * ‖x‖)
  · exact fun s => (integrable_residual_eval φ hφ μ K hDz hzero s x).aestronglyMeasurable
  · exact fun s => Eventually.of_forall (fun γ => norm_residual_le φ hφ K hDz hzero x (γ s))
  · exact integrable_const _
  · exact Eventually.of_forall fun γ =>
      (hφ.continuous.comp (continuous_const.prodMk continuous_id)).comp γ.continuous

include hφ hDz hzero in
omit [CompleteSpace Z] in
private theorem lipschitzWith_averagedResidual (s : Depth) :
    LipschitzWith K (averagedResidual φ μ s) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  unfold averagedResidual
  rw [← integral_sub (integrable_residual_eval φ hφ μ K hDz hzero s x)
    (integrable_residual_eval φ hφ μ K hDz hzero s y)]
  simpa using norm_integral_le_of_norm_le_const
    (Eventually.of_forall (fun γ : ParameterPath Θ => norm_residual_sub_le φ hφ K hDz x y (γ s)) :
      ∀ᵐ γ ∂μ, ‖φ x (γ s) - φ y (γ s)‖ ≤ (K : ℝ) * ‖x - y‖)

include hφ hDz hzero in
/-- Equation (6) is well-posed for any prescribed probability path law.
The norm bound is pointwise in depth and the input as in (14). -/
theorem fixedProfile_forward_exists_unique (V : X →L[ℝ] Z) :
    ∃ z : ℝ → X → Z, ContinuumForward V φ μ z ∧
      (∀ (s : Depth) x, ‖z s x‖ ≤ ‖V x‖ * Real.exp ((K : ℝ) * s)) ∧
      ∀ z' : ℝ → X → Z, ContinuumForward V φ μ z' →
        ∀ (s : Depth) x, z s x = z' s x := by
  classical
  let F (s : ℝ) (x : Z) := if hs : s ∈ unitInterval then averagedResidual φ μ ⟨s, hs⟩ x else 0
  have hF (s : Depth) (x : Z) : F s x = averagedResidual φ μ s x := dif_pos s.property
  have hLip (t : ℝ) (ht : t ∈ unitInterval) : LipschitzWith K (F t) := by
    rw [show F t = averagedResidual φ μ ⟨t, ht⟩ from funext fun x => dif_pos ht]
    exact lipschitzWith_averagedResidual φ hφ μ K hDz hzero ⟨t, ht⟩
  have hc (x : Z) : ContinuousOn (fun t => F t x) unitInterval := by
    apply continuousOn_iff_continuous_restrict.mpr
    change Continuous (fun s : Depth => F s x)
    simpa only [hF] using continuous_averagedResidual_depth φ hφ μ K hDz hzero x
  have hf0 (t : ℝ) (ht : t ∈ unitInterval) : F t 0 = 0 := by
    rw [show F t 0 = averagedResidual φ μ ⟨t, ht⟩ 0 from dif_pos ht]
    simp [averagedResidual, hzero]
  have hsol (x : X) := depthFlow_exists_unique F K zero_le_one hLip hc hf0 (V x)
  choose u hu using hsol
  refine ⟨fun s x => u x s, ⟨fun x => (hu x).1, ?_⟩, ?_, ?_⟩
  · intro s x
    simpa only [hF] using (hu x).2.1 s s.property
  · exact fun s x => (hu x).2.2.1 s s.property
  · intro z' hz' s x
    exact (hu x).2.2.2 (fun t => z' t x) (hz'.1 x)
      (fun t ht => by simpa only [hF (⟨t, ht⟩ : Depth)] using hz'.2 ⟨t, ht⟩ x) s.property

include hφ in
omit [CompleteSpace Z] [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] in
private theorem continuous_stateJacobian :
    Continuous (fun p : Z × Θ => fderiv ℝ (fun z => φ z p.2) p.1) := by
  have hs : ContDiff ℝ 1 (Function.uncurry (fun (za : Z × Θ) (z : Z) => φ z za.2)) :=
    hφ.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  exact (hs.fderiv (n := 0) (g := Prod.fst) contDiff_fst (by decide)).continuous

include hφ hDz in
omit [CompleteSpace Z] in
/-- Continuous dependence of the averaged state Jacobian on depth and the
current point, even though the underlying probability law need not be
compactly supported in path space. -/
theorem continuous_averagedStateJacobian :
    Continuous (fun p : Depth × Z => averagedStateJacobian φ μ p.1 p.2) := by
  have hJ := continuous_stateJacobian φ hφ
  apply continuous_of_dominated (bound := fun _ => (K : ℝ))
  · intro q
    exact measurable_from_parameter_eval μ (fun a => fderiv ℝ (fun z => φ z a) q.2)
      (hJ.comp (continuous_const.prodMk continuous_id)) q.1
  · exact fun q => Eventually.of_forall (fun γ => hDz q.2 (γ q.1))
  · exact integrable_const _
  · exact Eventually.of_forall (fun γ => hJ.comp
      (continuous_snd.prodMk (γ.continuous.comp continuous_fst)))

include hDz in
omit [CompleteSpace Z] [NormedSpace ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [SecondCountableTopology Θ] in
private theorem norm_averagedStateJacobian_le (s : Depth) (x : Z) :
    ‖averagedStateJacobian φ μ s x‖ ≤ (K : ℝ) := by
  unfold averagedStateJacobian
  simpa using norm_integral_le_of_norm_le_const
    (Eventually.of_forall (fun γ : ParameterPath Θ => hDz x (γ s)) :
      ∀ᵐ γ ∂μ, ‖fderiv ℝ (fun z => φ z (γ s)) x‖ ≤ (K : ℝ))

omit [CompleteSpace Z] in
private theorem reflect_depth_derivative {g : ℝ → Z} {t : ℝ} {v : Z}
    (hg : HasDerivWithinAt g v unitInterval (1 - t)) :
    HasDerivWithinAt (fun r => g (1 - r)) (-v) unitInterval t := by
  have hd : HasDerivWithinAt (fun r : ℝ => 1 - r) (-1 : ℝ) unitInterval t :=
    ((hasDerivAt_id t).const_sub 1).hasDerivWithinAt
  have hm : MapsTo (fun r : ℝ => 1 - r) unitInterval unitInterval :=
    fun r hr => (unitInterval.symm ⟨r, hr⟩).property
  simpa only [Function.comp_apply, neg_one_smul] using hg.scomp t hd hm

include hφ hDz in
/-- Equation (7) is well-posed for the prescribed law and its forward
solution. Time reversal produces a genuine terminal-value solution. -/
theorem fixedProfile_adjoint_exists_unique {V : X →L[ℝ] Z}
    {z : ℝ → X → Z} (hz : ContinuumForward V φ μ z) :
    ∃ p : ℝ → X → Z → Z, ContinuumAdjoint φ μ z p ∧
      (∀ (s : Depth) x y, ‖p s x y‖ ≤ ‖z 1 x - y‖ * Real.exp ((K : ℝ) * (1 - s))) ∧
      ∀ p' : ℝ → X → Z → Z, ContinuumAdjoint φ μ z p' →
        ∀ (s : Depth) x y, p s x y = p' s x y := by
  classical
  let A (s : Depth) (x : X) := averagedStateJacobian φ μ s (z s x)
  let H (t : ℝ) (x : X) (v : Z) :=
    if ht : t ∈ unitInterval then (ContinuousLinearMap.adjoint (A (unitInterval.symm ⟨t, ht⟩) x)) v
    else 0
  have hH (s : Depth) (x : X) (v : Z) :
      H s x v = ContinuousLinearMap.adjoint (A (unitInterval.symm s) x) v := dif_pos s.property
  have hHrev (s : Depth) (x : X) (v : Z) :
      H (1 - (s : ℝ)) x v = ContinuousLinearMap.adjoint (A s x) v := by
    rw [← unitInterval.coe_symm_eq, hH, unitInterval.symm_symm]
  have hL (x : X) (t : ℝ) (ht : t ∈ unitInterval) : LipschitzWith K (H t x) := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro v w
    rw [hH (⟨t, ht⟩ : Depth) x v, hH (⟨t, ht⟩ : Depth) x w, ← map_sub]
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_right
      (norm_averagedStateJacobian_le φ μ K hDz _ _) (norm_nonneg _)
  have hc (x : X) (v : Z) : ContinuousOn (fun t => H t x v) unitInterval := by
    have hzON : ContinuousOn (fun s : ℝ => z s x) unitInterval := by
      intro s hs
      exact (hz.2 ⟨s, hs⟩ x).continuousWithinAt
    have hzC : Continuous (fun s : Depth => z s x) :=
      continuousOn_iff_continuous_restrict.mp hzON
    have hA : Continuous (fun s : Depth => A s x) :=
      (continuous_averagedStateJacobian φ hφ μ K hDz).comp (continuous_id.prodMk hzC)
    apply continuousOn_iff_continuous_restrict.mpr
    change Continuous (fun s : Depth => H s x v)
    simp only [hH]
    exact ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Z) (F := Z)).continuous.comp
      (hA.comp unitInterval.continuous_symm)).clm_apply continuous_const
  have hz0 (x : X) (t : ℝ) (ht : t ∈ unitInterval) : H t x 0 = 0 := by
    rw [hH (⟨t, ht⟩ : Depth) x 0, map_zero]
  have hsol (x : X) (y : Z) := depthFlow_exists_unique
    (fun t v => H t x v) K zero_le_one (hL x) (hc x) (hz0 x) (z 1 x - y)
  choose u hu using hsol
  refine ⟨fun s x y => u x y (1 - s), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y
    simpa only [sub_self] using (hu x y).1
  · intro s x y
    simpa only [hHrev] using reflect_depth_derivative
      ((hu x y).2.1 (1 - (s : ℝ)) (unitInterval.symm s).property)
  · exact fun s x y => (hu x y).2.2.1 (1 - (s : ℝ)) (unitInterval.symm s).property
  · intro p' hp' s x y
    have hp₀ : p' (1 - 0) x y = z 1 x - y := by simpa only [sub_zero] using hp'.1 x y
    have hpD (t : ℝ) (ht : t ∈ unitInterval) :
        HasDerivWithinAt (fun r => p' (1 - r) x y)
          (H t x (p' (1 - t) x y)) unitInterval t := by
      simpa only [hH (⟨t, ht⟩ : Depth), neg_neg] using
        reflect_depth_derivative (hp'.2 (unitInterval.symm ⟨t, ht⟩) x y)
    have heq := (hu x y).2.2.2 (fun r => p' (1 - r) x y) hp₀ hpD
      (unitInterval.symm s).property
    change u x y (1 - (s : ℝ)) = p' (1 - (1 - (s : ℝ))) x y at heq
    simpa only [sub_sub_cancel] using heq

end CompositionalNetwork
