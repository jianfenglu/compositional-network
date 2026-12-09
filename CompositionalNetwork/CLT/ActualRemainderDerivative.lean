module

public import CompositionalNetwork.CLT.TransposedTaylorRemainder
public import CompositionalNetwork.CLT.ThirdDerivativeBounds
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Joint and restricted derivatives used to instantiate the Taylor
argument at the actual forward, state-Jacobian and parameter-Jacobian rows. -/

public section
namespace CompositionalNetwork.CLT

open scoped NNReal

variable {Z Θ F : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Separate the two physical perturbation slots inside the true joint derivative. -/
theorem jointDerivative_split {f : Z × Θ → F} (hf : Differentiable ℝ f)
    (z g : Z) (a q : Θ) :
    fderiv ℝ f (z, a) (g, q) =
      fderiv ℝ (fun u => f (u, a)) z g + fderiv ℝ (fun b => f (z, b)) a q := by
  have hz := ((hf (z, a)).hasFDerivAt.comp z (f := fun u : Z => (u, a))
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z a)).fderiv
  have hΘ := ((hf (z, a)).hasFDerivAt.comp a (f := fun b : Θ => (z, b))
    (hasFDerivAt_prodMk_right z a)).fderiv
  simp only [Function.comp_def] at hz hΘ
  rw [hz, hΘ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (z, a) (g, q) = fderiv ℝ f (z, a) (g, 0) + fderiv ℝ f (z, a) (0, q)
  rw [← map_add]
  simp

private noncomputable def restrictFirstDerivative {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (j : U →L[ℝ] (Z × Θ)) : ((Z × Θ) →L[ℝ] Z) →L[ℝ] (U →L[ℝ] Z) :=
  (ContinuousLinearMap.compL ℝ U (Z × Θ) Z).flip j

private theorem actualStatePartial_eq_restriction {φ : Z → Θ → Z}
    (h : Differentiable ℝ (Function.uncurry φ)) (p : Z × Θ) :
    Function.uncurry (continuumStatePartial φ) p =
      restrictFirstDerivative (ContinuousLinearMap.inl ℝ Z Θ) (fderiv ℝ (Function.uncurry φ) p) := by
  rcases p with ⟨z,a⟩
  exact ((h (z, a)).hasFDerivAt.comp z (f := fun u : Z => (u, a))
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z a)).fderiv

private theorem actualParameterPartial_eq_restriction {φ : Z → Θ → Z}
    (h : Differentiable ℝ (Function.uncurry φ)) (p : Z × Θ) :
    Function.uncurry (continuumParameterPartial φ) p =
      restrictFirstDerivative (ContinuousLinearMap.inr ℝ Z Θ) (fderiv ℝ (Function.uncurry φ) p) := by
  rcases p with ⟨z,a⟩
  exact ((h (z, a)).hasFDerivAt.comp a (f := fun b : Θ => (z, b))
    (hasFDerivAt_prodMk_right z a)).fderiv

set_option maxHeartbeats 1000000 in
private theorem exists_restricted_actualJacobianTaylor
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {φ : Z → Θ → Z} (j : U →L[ℝ] (Z × Θ))
    (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (K₃ : ℝ≥0) (hB : JointThirdBound φ K₃) :
    let f (x : Z × Θ) := restrictFirstDerivative j (fderiv ℝ (Function.uncurry φ) x)
    Differentiable ℝ f ∧ ∃ K : ℝ≥0, LipschitzWith K (fderiv ℝ f) := by
  let R := restrictFirstDerivative j
  let L : ((Z × Θ) →L[ℝ] ((Z × Θ) →L[ℝ] Z)) →L[ℝ] ((Z × Θ) →L[ℝ] (U →L[ℝ] Z)) :=
    ContinuousLinearMap.compL ℝ (Z × Θ) ((Z × Θ) →L[ℝ] Z) (U →L[ℝ] Z) R
  let f (x : Z × Θ) := R (fderiv ℝ (Function.uncurry φ) x)
  change Differentiable ℝ f ∧ _
  have hdif : Differentiable ℝ (fderiv ℝ (Function.uncurry φ)) :=
    (h₃.fderiv_right (m := 2) (by decide)).differentiable (by decide)
  have hd (x : Z × Θ) : HasFDerivAt f (L (jointSecond φ x)) x :=
    R.hasFDerivAt.comp x ((hdif x).hasFDerivAt)
  have he : fderiv ℝ f = fun x => L (jointSecond φ x) :=
    funext fun x => (hd x).fderiv
  refine ⟨fun x => (hd x).differentiableAt, ?_⟩
  rw [he]
  have hL := ContinuousLinearMap.lipschitz (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := (Z × Θ) →L[ℝ] ((Z × Θ) →L[ℝ] Z)) (F := (Z × Θ) →L[ℝ] (U →L[ℝ] Z)) L
  exact ⟨_, hL.comp (lipschitz_jointSecond φ K₃ h₃ hB)⟩

theorem exists_actualStateJacobianTaylor {φ : Z → Θ → Z}
    (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (K₃ : ℝ≥0) (hB : JointThirdBound φ K₃) :
    Differentiable ℝ (Function.uncurry (continuumStatePartial φ)) ∧
      ∃ K : ℝ≥0, LipschitzWith K (fderiv ℝ (Function.uncurry (continuumStatePartial φ))) := by
  rw [funext (actualStatePartial_eq_restriction (h₃.differentiable (by decide)))]
  exact exists_restricted_actualJacobianTaylor (ContinuousLinearMap.inl ℝ Z Θ) h₃ K₃ hB

theorem exists_actualParameterJacobianTaylor {φ : Z → Θ → Z}
    (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (K₃ : ℝ≥0) (hB : JointThirdBound φ K₃) :
    Differentiable ℝ (Function.uncurry (continuumParameterPartial φ)) ∧
      ∃ K : ℝ≥0, LipschitzWith K (fderiv ℝ (Function.uncurry (continuumParameterPartial φ))) := by
  rw [funext (actualParameterPartial_eq_restriction (h₃.differentiable (by decide)))]
  exact exists_restricted_actualJacobianTaylor (ContinuousLinearMap.inr ℝ Z Θ) h₃ K₃ hB

end CompositionalNetwork.CLT
