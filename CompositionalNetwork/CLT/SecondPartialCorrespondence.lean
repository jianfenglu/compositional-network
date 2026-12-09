module

public import CompositionalNetwork.CLT.ThirdDerivativeBounds
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! The four restricted Hessians are the actual partial derivatives in (43)–(46). -/

public section

namespace CompositionalNetwork.CLT

variable {Z Θ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

private noncomputable def restrictFirst {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (j : V →L[ℝ] (Z × Θ)) : ((Z × Θ) →L[ℝ] Z) →L[ℝ] (V →L[ℝ] Z) :=
  (ContinuousLinearMap.compL ℝ V (Z × Θ) Z).flip j

private theorem restrictSecond_eq_chain
    {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i : U →L[ℝ] (Z × Θ)) (j : V →L[ℝ] (Z × Θ))
    (A : (Z × Θ) →L[ℝ] ((Z × Θ) →L[ℝ] Z)) :
    restrictSecond i j A = (restrictFirst j).comp (A.comp i) := by
  ext u v
  simp [restrictFirst]

variable {φ : Z → Θ → Z}

private theorem stateFirst_eq (h : Differentiable ℝ (Function.uncurry φ)) (z : Z) (a : Θ) :
    continuumStatePartial φ z a =
      restrictFirst (ContinuousLinearMap.inl ℝ Z Θ) (fderiv ℝ (Function.uncurry φ) (z, a)) :=
  ((h (z, a)).hasFDerivAt.comp z (f := fun w : Z => (w, a))
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z a)).fderiv

private theorem parameterFirst_eq (h : Differentiable ℝ (Function.uncurry φ)) (z : Z) (a : Θ) :
    continuumParameterPartial φ z a =
      restrictFirst (ContinuousLinearMap.inr ℝ Z Θ) (fderiv ℝ (Function.uncurry φ) (z, a)) :=
  ((h (z, a)).hasFDerivAt.comp a (hasFDerivAt_prodMk_right z a)).fderiv

theorem stateStateSecond_eq (h : ContDiff ℝ 2 (Function.uncurry φ)) (z : Z) (a : Θ) :
    fderiv ℝ (fun x => continuumStatePartial φ x a) z =
      restrictSecond (ContinuousLinearMap.inl ℝ Z Θ) (ContinuousLinearMap.inl ℝ Z Θ)
        (jointSecond φ (z, a)) := by
  have h₁ := h.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have h₂ : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry φ)) := h.fderiv_right (m := 1) (by decide)
  rw [show (fun x => continuumStatePartial φ x a) =
    (fun x => restrictFirst (ContinuousLinearMap.inl ℝ Z Θ) (fderiv ℝ (Function.uncurry φ) (x, a))) from
      funext fun x => stateFirst_eq h₁ x a]
  rw [restrictSecond_eq_chain]
  exact ((restrictFirst (ContinuousLinearMap.inl ℝ Z Θ)).hasFDerivAt.comp z
    ((h₂.differentiable_one (z, a)).hasFDerivAt.comp z (f := fun x : Z => (x, a))
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) z a))).fderiv

theorem parameterStateSecond_eq (h : ContDiff ℝ 2 (Function.uncurry φ)) (z : Z) (a : Θ) :
    fderiv ℝ (continuumStatePartial φ z) a =
      restrictSecond (ContinuousLinearMap.inr ℝ Z Θ) (ContinuousLinearMap.inl ℝ Z Θ)
        (jointSecond φ (z, a)) := by
  have h₁ := h.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have h₂ : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry φ)) := h.fderiv_right (m := 1) (by decide)
  rw [show continuumStatePartial φ z =
    (fun a => restrictFirst (ContinuousLinearMap.inl ℝ Z Θ) (fderiv ℝ (Function.uncurry φ) (z, a))) from
      funext fun a => stateFirst_eq h₁ z a]
  rw [restrictSecond_eq_chain]
  exact ((restrictFirst (ContinuousLinearMap.inl ℝ Z Θ)).hasFDerivAt.comp a
    ((h₂.differentiable_one (z, a)).hasFDerivAt.comp a (hasFDerivAt_prodMk_right z a))).fderiv

theorem stateParameterSecond_eq (h : ContDiff ℝ 2 (Function.uncurry φ)) (z : Z) (a : Θ) :
    fderiv ℝ (fun x => continuumParameterPartial φ x a) z =
      restrictSecond (ContinuousLinearMap.inl ℝ Z Θ) (ContinuousLinearMap.inr ℝ Z Θ)
        (jointSecond φ (z, a)) := by
  have h₁ := h.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have h₂ : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry φ)) := h.fderiv_right (m := 1) (by decide)
  rw [show (fun x => continuumParameterPartial φ x a) =
    (fun x => restrictFirst (ContinuousLinearMap.inr ℝ Z Θ) (fderiv ℝ (Function.uncurry φ) (x, a))) from
      funext fun x => parameterFirst_eq h₁ x a]
  rw [restrictSecond_eq_chain]
  exact ((restrictFirst (ContinuousLinearMap.inr ℝ Z Θ)).hasFDerivAt.comp z
    ((h₂.differentiable_one (z, a)).hasFDerivAt.comp z (f := fun x : Z => (x, a))
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) z a))).fderiv

theorem parameterParameterSecond_eq (h : ContDiff ℝ 2 (Function.uncurry φ)) (z : Z) (a : Θ) :
    fderiv ℝ (continuumParameterPartial φ z) a =
      restrictSecond (ContinuousLinearMap.inr ℝ Z Θ) (ContinuousLinearMap.inr ℝ Z Θ)
        (jointSecond φ (z, a)) := by
  have h₁ := h.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have h₂ : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry φ)) := h.fderiv_right (m := 1) (by decide)
  rw [show continuumParameterPartial φ z =
    (fun a => restrictFirst (ContinuousLinearMap.inr ℝ Z Θ) (fderiv ℝ (Function.uncurry φ) (z, a))) from
      funext fun a => parameterFirst_eq h₁ z a]
  rw [restrictSecond_eq_chain]
  exact ((restrictFirst (ContinuousLinearMap.inr ℝ Z Θ)).hasFDerivAt.comp a
    ((h₂.differentiable_one (z, a)).hasFDerivAt.comp a (hasFDerivAt_prodMk_right z a))).fderiv

end CompositionalNetwork.CLT
