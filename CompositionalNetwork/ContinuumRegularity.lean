module

public import CompositionalNetwork.Continuum
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! # Derivative hypotheses for the continuum stability argument
Assumption 2.2(ii) gives bounds on the two first partials and three
second partials. The fourth operator bound follows from symmetry of the
second derivative; it is not an additional manuscript assumption.
-/

@[expose] public section

open Set
open scoped NNReal

namespace CompositionalNetwork

variable {Z Θ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- State partial derivative of the residual block, as an operator-valued function. -/
noncomputable def continuumStatePartial (φ : Z → Θ → Z) (z : Z) (a : Θ) : Z →L[ℝ] Z :=
  fderiv ℝ (fun x => φ x a) z

/-- Parameter partial derivative of the residual block. -/
noncomputable def continuumParameterPartial (φ : Z → Θ → Z) (z : Z) (a : Θ) : Θ →L[ℝ] Z :=
  fderiv ℝ (φ z) a

/-- Analytic inputs to the actual depth/adjoint and trajectory comparison.
All bounds use one constant, as one may under Assumption 2.2(ii). -/
structure ContinuumResidualRegularity (φ : Z → Θ → Z) (K : ℝ≥0) : Prop where
  smooth : ContDiff ℝ 2 (Function.uncurry φ)
  zero : ∀ a, φ 0 a = 0
  state_bound : ∀ z a, ‖continuumStatePartial φ z a‖ ≤ (K : ℝ)
  parameter_bound : ∀ z a, ‖continuumParameterPartial φ z a‖ ≤ (K : ℝ)
  state_lipschitz : ∀ a, LipschitzWith K (fun z => φ z a)
  parameter_lipschitz : ∀ z, LipschitzWith K (φ z)
  statePartial_state_lipschitz : ∀ a, LipschitzWith K (fun z => continuumStatePartial φ z a)
  statePartial_parameter_lipschitz : ∀ z, LipschitzWith K (continuumStatePartial φ z)
  parameterPartial_state_lipschitz : ∀ a, LipschitzWith K (fun z => continuumParameterPartial φ z a)
  parameterPartial_parameter_lipschitz : ∀ z, LipschitzWith K (continuumParameterPartial φ z)
  parameterPartial_continuous : Continuous (Function.uncurry (continuumParameterPartial φ))

private theorem lipschitzWith_of_fderiv_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : Differentiable ℝ f) (K : ℝ≥0)
    (hD : ∀ x, ‖fderiv ℝ f x‖ ≤ (K : ℝ)) :
    LipschitzWith K f := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun _ _ => hf.differentiableAt) (fun z _ => hD z) convex_univ (mem_univ y) (mem_univ x)

private noncomputable def contStateRestrict :
    ((Z × Θ) →L[ℝ] Z) →L[ℝ] (Z →L[ℝ] Z) :=
  (ContinuousLinearMap.compL ℝ Z (Z × Θ) Z).flip (ContinuousLinearMap.inl ℝ Z Θ)

private noncomputable def contParameterRestrict :
    ((Z × Θ) →L[ℝ] Z) →L[ℝ] (Θ →L[ℝ] Z) :=
  (ContinuousLinearMap.compL ℝ Θ (Z × Θ) Z).flip (ContinuousLinearMap.inr ℝ Z Θ)

private theorem statePartial_eq_restrict {φ : Z → Θ → Z}
    (h : Differentiable ℝ (Function.uncurry φ)) (z : Z) (a : Θ) :
    continuumStatePartial φ z a = contStateRestrict (fderiv ℝ (Function.uncurry φ) (z, a)) :=
  ((h (z, a)).hasFDerivAt.comp z (f := fun w : Z => (w, a)) (hasFDerivAt_prodMk_left (𝕜 := ℝ) z a)).fderiv

private theorem parameterPartial_eq_restrict {φ : Z → Θ → Z}
    (h : Differentiable ℝ (Function.uncurry φ)) (z : Z) (a : Θ) :
    continuumParameterPartial φ z a =
      contParameterRestrict (fderiv ℝ (Function.uncurry φ) (z, a)) :=
  ((h (z, a)).hasFDerivAt.comp a (hasFDerivAt_prodMk_right z a)).fderiv

/-- Equality of the two mixed partials after exchanging their arguments.
This is the usual Hessian symmetry, applied to the joint real C² block. -/
theorem continuum_mixedPartial_apply_eq
    {φ : Z → Θ → Z} (h : ContDiff ℝ 2 (Function.uncurry φ))
    (z : Z) (a : Θ) (v : Z) (u : Θ) :
    fderiv ℝ (fun x => continuumParameterPartial φ x a) z v u =
      fderiv ℝ (continuumStatePartial φ z) a u v := by
  have h₁ := h.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have hdf : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry φ)) :=
    h.fderiv_right (m := 1) (by decide)
  have hd := hdf.differentiable_one (z, a)
  let A := fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (z, a)
  have hL : fderiv ℝ (continuumStatePartial φ z) a =
      contStateRestrict.comp (A.comp (ContinuousLinearMap.inr ℝ Z Θ)) := by
    have eq : continuumStatePartial φ z =
      (fun a => contStateRestrict (fderiv ℝ (Function.uncurry φ) (z, a))) :=
      funext (statePartial_eq_restrict h₁ z)
    rw [eq]
    exact (contStateRestrict.hasFDerivAt.comp a
      (hd.hasFDerivAt.comp a (hasFDerivAt_prodMk_right z a))).fderiv
  have hR : fderiv ℝ (fun x => continuumParameterPartial φ x a) z =
      contParameterRestrict.comp (A.comp (ContinuousLinearMap.inl ℝ Z Θ)) := by
    have eq : (fun z => continuumParameterPartial φ z a) =
      (fun z => contParameterRestrict (fderiv ℝ (Function.uncurry φ) (z, a))) :=
      funext (fun z => parameterPartial_eq_restrict h₁ z a)
    rw [eq]
    exact (contParameterRestrict.hasFDerivAt.comp z
      (hd.hasFDerivAt.comp z (f := fun w : Z => (w, a)) (hasFDerivAt_prodMk_left (𝕜 := ℝ) z a))).fderiv
  rw [hR, hL]
  exact h.contDiffAt.isSymmSndFDerivAt
    (by simp : minSmoothness ℝ 2 ≤ 2)
    (ContinuousLinearMap.inl ℝ Z Θ v) (ContinuousLinearMap.inr ℝ Z Θ u)

private theorem norm_other_mixedPartial_le
    {φ : Z → Θ → Z} (h : ContDiff ℝ 2 (Function.uncurry φ))
    (K : ℝ≥0)
    (hZΘ : ∀ z a, ‖fderiv ℝ (continuumStatePartial φ z) a‖ ≤ (K : ℝ))
    (z : Z) (a : Θ) :
    ‖fderiv ℝ (fun x => continuumParameterPartial φ x a) z‖ ≤ (K : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg (fun v => ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg K.coe_nonneg (norm_nonneg v)) (fun u => ?_)
  rw [continuum_mixedPartial_apply_eq h]
  calc
    ‖fderiv ℝ (continuumStatePartial φ z) a u v‖
      ≤ ‖fderiv ℝ (continuumStatePartial φ z) a u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (((K : ℝ) * ‖u‖) * ‖v‖) := mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hZΘ z a) (norm_nonneg u))) (norm_nonneg v)
    _ = _ := mul_right_comm _ _ _

/-- The exact two first and three second partial bounds from Assumption
2.2(ii) imply every regularity input used for the continuum stability proof. -/
theorem continuumResidualRegularity_of_partialBounds
    {φ : Z → Θ → Z} (K : ℝ≥0)
    (h : ContDiff ℝ 2 (Function.uncurry φ)) (hzero : ∀ a, φ 0 a = 0)
    (hZ : ∀ z a, ‖continuumStatePartial φ z a‖ ≤ (K : ℝ))
    (hΘ : ∀ z a, ‖continuumParameterPartial φ z a‖ ≤ (K : ℝ))
    (hZZ : ∀ z a, ‖fderiv ℝ (fun x => continuumStatePartial φ x a) z‖ ≤ (K : ℝ))
    (hZΘ : ∀ z a, ‖fderiv ℝ (continuumStatePartial φ z) a‖ ≤ (K : ℝ))
    (hΘΘ : ∀ z a, ‖fderiv ℝ (continuumParameterPartial φ z) a‖ ≤ (K : ℝ)) :
    ContinuumResidualRegularity φ K := by
  have h₁ := h.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have hdf : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry φ)) :=
    h.fderiv_right (m := 1) (by decide)
  have hzEq : Function.uncurry (continuumStatePartial φ) =
      fun za : Z × Θ => contStateRestrict (fderiv ℝ (Function.uncurry φ) za) :=
    funext (fun za => statePartial_eq_restrict h₁ za.1 za.2)
  have hθEq : Function.uncurry (continuumParameterPartial φ) =
      fun za : Z × Θ => contParameterRestrict (fderiv ℝ (Function.uncurry φ) za) :=
    funext (fun za => parameterPartial_eq_restrict h₁ za.1 za.2)
  have hZD : Differentiable ℝ (Function.uncurry (continuumStatePartial φ)) := by
    rw [hzEq]
    exact contStateRestrict.differentiable.comp hdf.differentiable_one
  have hΘD : Differentiable ℝ (Function.uncurry (continuumParameterPartial φ)) := by
    rw [hθEq]
    exact contParameterRestrict.differentiable.comp hdf.differentiable_one
  have left (f : Z × Θ → Z) (hf : Differentiable ℝ f) (a : Θ) :
      Differentiable ℝ (fun z => f (z, a)) :=
    hf.comp (differentiable_id.prodMk (differentiable_const (c := a)))
  have right (f : Z × Θ → Z) (hf : Differentiable ℝ f) (z : Z) :
      Differentiable ℝ (fun a => f (z, a)) :=
    hf.comp ((differentiable_const (c := z)).prodMk differentiable_id)
  refine ⟨h, hzero, hZ, hΘ, ?_, ?_, ?_, ?_, ?_, ?_, hΘD.continuous⟩
  · exact fun a => lipschitzWith_of_fderiv_bound (left _ h₁ a) K (fun z => hZ z a)
  · exact fun z => lipschitzWith_of_fderiv_bound (right _ h₁ z) K (hΘ z)
  · exact fun a => lipschitzWith_of_fderiv_bound
      (hZD.comp (differentiable_id.prodMk (differentiable_const (c := a)))) K (fun z => hZZ z a)
  · exact fun z => lipschitzWith_of_fderiv_bound
      (hZD.comp ((differentiable_const (c := z)).prodMk differentiable_id)) K (hZΘ z)
  · exact fun a => lipschitzWith_of_fderiv_bound
      (hΘD.comp (differentiable_id.prodMk (differentiable_const (c := a)))) K
      (fun z => norm_other_mixedPartial_le h K hZΘ z a)
  · exact fun z => lipschitzWith_of_fderiv_bound
      (hΘD.comp ((differentiable_const (c := z)).prodMk differentiable_id)) K (hΘΘ z)


/-- Supplier directly from the sum bound printed in Assumption 2.2(ii). -/
theorem continuumResidualRegularity_of_jointPartialBound
    {φ : Z → Θ → Z} {C : ℝ}
    (h : ContDiff ℝ 2 (Function.uncurry φ)) (hzero : ∀ a, φ 0 a = 0)
    (hB : ∀ z a,
      ‖continuumStatePartial φ z a‖ +
      ‖continuumParameterPartial φ z a‖ +
      ‖fderiv ℝ (fun x => continuumStatePartial φ x a) z‖ +
      ‖fderiv ℝ (continuumStatePartial φ z) a‖ +
      ‖fderiv ℝ (continuumParameterPartial φ z) a‖ ≤ C) :
    ContinuumResidualRegularity φ (Real.toNNReal C) := by
  apply continuumResidualRegularity_of_partialBounds (Real.toNNReal C) h hzero
  all_goals
    intro z a
    apply le_trans _ (Real.le_coe_toNNReal C)
    linarith only [hB z a, norm_nonneg (continuumStatePartial φ z a),
      norm_nonneg (continuumParameterPartial φ z a),
      norm_nonneg (fderiv ℝ (fun x => continuumStatePartial φ x a) z),
      norm_nonneg (fderiv ℝ (continuumStatePartial φ z) a),
      norm_nonneg (fderiv ℝ (continuumParameterPartial φ z) a)]

/-- Joint control by state plus label displacement for the parameter
Jacobian in the data-integrated velocity. -/
theorem ContinuumResidualRegularity.norm_parameterPartial_sub_le
    {φ : Z → Θ → Z} {K : ℝ≥0} (h : ContinuumResidualRegularity φ K)
    (z w : Z) (a b : Θ) :
    ‖continuumParameterPartial φ z a - continuumParameterPartial φ w b‖
      ≤ (K : ℝ) * (‖z - w‖ + ‖a - b‖) := by
  calc
    _ ≤ ‖continuumParameterPartial φ z a - continuumParameterPartial φ w a‖ +
        ‖continuumParameterPartial φ w a - continuumParameterPartial φ w b‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le
        (continuumParameterPartial φ z a - continuumParameterPartial φ w a)
        (continuumParameterPartial φ w a - continuumParameterPartial φ w b)
    _ ≤ (K : ℝ) * ‖z - w‖ + (K : ℝ) * ‖a - b‖ :=
      add_le_add ((h.parameterPartial_state_lipschitz a).norm_sub_le z w)
        ((h.parameterPartial_parameter_lipschitz w).norm_sub_le a b)
    _ = _ := (mul_add _ _ _).symm

end CompositionalNetwork
