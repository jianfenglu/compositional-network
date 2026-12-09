module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Real Hilbert transpose followed by genuine evaluation on the adjoint state. -/

public section

namespace CompositionalNetwork.CLT

variable {U Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

private noncomputable def transposeCLM : (Z →L[ℝ] Z) →L[ℝ] (Z →L[ℝ] Z) :=
  { toFun := ContinuousLinearMap.adjoint
    map_add' := map_add _
    map_smul' := fun c A => by simp
    cont := ContinuousLinearMap.adjoint.continuous }

/-- The operator (u\mapsto (J[u])^\top p). -/
noncomputable def adjointAction (J : U →L[ℝ] (Z →L[ℝ] Z)) (p : Z) : U →L[ℝ] Z :=
  (ContinuousLinearMap.apply ℝ Z p).comp ((transposeCLM (Z := Z)).comp J)

@[simp] theorem adjointAction_apply (J : U →L[ℝ] (Z →L[ℝ] Z)) (p : Z) (u : U) :
    adjointAction J p u = (J u).adjoint p := by
  unfold adjointAction transposeCLM
  rfl

theorem norm_adjointAction_le (J : U →L[ℝ] (Z →L[ℝ] Z)) (p : Z) :
    ‖adjointAction J p‖ ≤ ‖J‖ * ‖p‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg J) (norm_nonneg p))
  intro u
  rw [adjointAction_apply]
  calc
    ‖(J u).adjoint p‖ ≤ ‖(J u).adjoint‖ * ‖p‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖J u‖ * ‖p‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
    _ ≤ (‖J‖ * ‖u‖) * ‖p‖ :=
      mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg p)
    _ = _ := by ring

theorem adjointAction_sub_eq (J L : U →L[ℝ] (Z →L[ℝ] Z)) (p q : Z) :
    adjointAction J p - adjointAction L q =
      adjointAction (J - L) p + adjointAction L (p - q) := by
  ext u
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    adjointAction_apply, map_sub]
  abel

theorem norm_adjointAction_sub_le (J L : U →L[ℝ] (Z →L[ℝ] Z)) (p q : Z) :
    ‖adjointAction J p - adjointAction L q‖ ≤ ‖J - L‖ * ‖p‖ + ‖L‖ * ‖p - q‖ := by
  rw [adjointAction_sub_eq]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_adjointAction_le _ _) (norm_adjointAction_le _ _))

theorem continuous_adjointAction : Continuous
    (fun b : (U →L[ℝ] (Z →L[ℝ] Z)) × Z => adjointAction b.1 b.2) := by
  unfold adjointAction
  exact ((ContinuousLinearMap.apply ℝ Z).continuous.comp continuous_snd).clm_comp
    (continuous_const.clm_comp continuous_fst)

end CompositionalNetwork.CLT
