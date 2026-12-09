module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Rectangular real transposes in (45) and (46). -/

public section
namespace CompositionalNetwork.CLT

variable {U E F : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private noncomputable def transposeRectCLM : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) :=
  { toFun := ContinuousLinearMap.adjoint
    map_add' := map_add _
    map_smul' := fun c A => by simp
    cont := ContinuousLinearMap.adjoint.continuous }

/-- The genuine real transpose applied to a fixed codomain vector. -/
noncomputable def transposeApplication (J : U →L[ℝ] (E →L[ℝ] F)) (p : F) : U →L[ℝ] E :=
  (ContinuousLinearMap.apply ℝ E p).comp (transposeRectCLM.comp J)

@[simp] theorem transposeApplication_apply (J : U →L[ℝ] (E →L[ℝ] F)) (p : F) (u : U) :
    transposeApplication J p u = (J u).adjoint p := by
  unfold transposeApplication transposeRectCLM
  rfl

theorem norm_transposeApplication_le (J : U →L[ℝ] (E →L[ℝ] F)) (p : F) :
    ‖transposeApplication J p‖ ≤ ‖J‖ * ‖p‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg J) (norm_nonneg p))
  intro u
  rw [transposeApplication_apply]
  calc
    ‖(J u).adjoint p‖ ≤ ‖(J u).adjoint‖ * ‖p‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖J u‖ * ‖p‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
    _ ≤ (‖J‖ * ‖u‖) * ‖p‖ :=
      mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg p)
    _ = _ := by ring

theorem transposeApplication_sub_eq (J L : U →L[ℝ] (E →L[ℝ] F)) (p q : F) :
    transposeApplication J p - transposeApplication L q =
      transposeApplication (J - L) p + transposeApplication L (p - q) := by
  ext u
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    transposeApplication_apply, map_sub]
  abel

theorem norm_transposeApplication_sub_le (J L : U →L[ℝ] (E →L[ℝ] F)) (p q : F) :
    ‖transposeApplication J p - transposeApplication L q‖ ≤ ‖J - L‖ * ‖p‖ + ‖L‖ * ‖p - q‖ := by
  rw [transposeApplication_sub_eq]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_transposeApplication_le _ _) (norm_transposeApplication_le _ _))

theorem continuous_transposeApplication : Continuous
    (fun b : (U →L[ℝ] (E →L[ℝ] F)) × F => transposeApplication b.1 b.2) := by
  unfold transposeApplication
  exact ((ContinuousLinearMap.apply ℝ E).continuous.comp continuous_snd).clm_comp
    (continuous_const.clm_comp continuous_fst)

end CompositionalNetwork.CLT
