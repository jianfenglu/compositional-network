module

public import CompositionalNetwork.ContinuumRegularity
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Regularity upgrade used by the linearized operators (C.5)

Uniform third derivatives give operator-norm Lipschitz estimates for all
restricted second derivatives. Thus the time constants track the actual
deterministic characteristic uniformly in its unbounded initial label.
-/

public section

set_option synthInstance.maxSize 512

namespace CompositionalNetwork.CLT

open Set
open scoped NNReal

variable {Z Θ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- The joint, curried second derivative. -/
@[expose] noncomputable def jointSecond (φ : Z → Θ → Z) (x : Z × Θ) :
    (Z × Θ) →L[ℝ] ((Z × Θ) →L[ℝ] Z) :=
  fderiv ℝ (fderiv ℝ (Function.uncurry φ)) x

/-- The joint third derivative bound (equivalent to the usual uniformly
bounded coordinate third derivatives in the manuscript's finite dimensions). -/
def JointThirdBound (φ : Z → Θ → Z) (K : ℝ≥0) : Prop :=
  ∀ x : Z × Θ, ContinuousLinearMap.opNorm
    (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Z × Θ) (F := (Z × Θ) →L[ℝ] ((Z × Θ) →L[ℝ] Z))
    (σ₁₂ := RingHom.id ℝ) (fderiv ℝ (jointSecond φ) x) ≤ (K : ℝ)

theorem lipschitz_jointSecond (φ : Z → Θ → Z) (K : ℝ≥0)
    (h : ContDiff ℝ 3 (Function.uncurry φ)) (hB : JointThirdBound φ K) :
    LipschitzWith K (jointSecond φ) := by
  have h₁ : ContDiff ℝ 2 (fderiv ℝ (Function.uncurry φ)) :=
    h.fderiv_right (m := 2) (by decide)
  have h₂ : ContDiff ℝ 1 (jointSecond φ) := by
    unfold jointSecond
    exact h₁.fderiv_right (m := 1) (by decide)
  apply LipschitzWith.of_dist_le_mul (f := jointSecond φ)
  intro x y
  rw [dist_eq_norm (jointSecond φ x), dist_eq_norm x]
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := jointSecond φ) (𝕜 := ℝ) (fun z _ => (h₂.differentiable_one z)) (fun z _ => hB z)
    convex_univ (mem_univ y) (mem_univ x)

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Restrict the two arguments independently. This preserves precisely the
order of the two derivative slots in the printed coefficient definitions. -/
noncomputable def restrictSecond
    (i : U →L[ℝ] (Z × Θ)) (j : V →L[ℝ] (Z × Θ)) :
    ((Z × Θ) →L[ℝ] ((Z × Θ) →L[ℝ] Z)) →L[ℝ] (U →L[ℝ] (V →L[ℝ] Z)) :=
  ((ContinuousLinearMap.compL ℝ U ((Z × Θ) →L[ℝ] Z) (V →L[ℝ] Z))
      ((ContinuousLinearMap.compL ℝ V (Z × Θ) Z).flip j)).comp
    ((ContinuousLinearMap.compL ℝ U (Z × Θ) ((Z × Θ) →L[ℝ] Z)).flip i)

@[simp] theorem restrictSecond_apply
    (i : U →L[ℝ] (Z × Θ)) (j : V →L[ℝ] (Z × Θ))
    (D : (Z × Θ) →L[ℝ] ((Z × Θ) →L[ℝ] Z)) (u : U) (v : V) :
    restrictSecond i j D u v = D (i u) (j v) := by
  unfold restrictSecond
  simp

/-- Uniform joint-state-and-label Lipschitz bound for each second-order kernel. -/
theorem lipschitz_restrictSecond (φ : Z → Θ → Z) (K : ℝ≥0)
    (h : ContDiff ℝ 3 (Function.uncurry φ)) (hB : JointThirdBound φ K)
    (i : U →L[ℝ] (Z × Θ)) (j : V →L[ℝ] (Z × Θ)) :
    ∃ C : ℝ≥0, LipschitzWith C (fun x => restrictSecond i j (jointSecond φ x)) := by
  obtain ⟨C, hC, hCB⟩ := ContinuousLinearMap.bound (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := (Z × Θ) →L[ℝ] ((Z × Θ) →L[ℝ] Z)) (F := U →L[ℝ] (V →L[ℝ] Z))
      (restrictSecond i j)
  have hL : LipschitzWith ⟨C, hC.le⟩ (restrictSecond i j) :=
    by
      apply LipschitzWith.of_dist_le_mul (f := restrictSecond i j)
      intro x y
      rw [dist_eq_norm (restrictSecond i j x), dist_eq_norm x, ← map_sub]
      exact hCB (x - y)
  exact ⟨_, hL.comp (lipschitz_jointSecond φ K h hB)⟩

end CompositionalNetwork.CLT
