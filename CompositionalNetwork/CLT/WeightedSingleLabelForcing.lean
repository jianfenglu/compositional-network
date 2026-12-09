import CompositionalNetwork.CLT.FiniteForcing
import CompositionalNetwork.CLT.CoupledResponse
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! The actual piecewise-linear single-label forcing used in (228),(233). -/
namespace CompositionalNetwork.CLT
open MeasureTheory Set Filter

variable {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A single source depth contributes its literal clipped affine weight,
as a bounded linear transformation on the original readout. -/
noncomputable def weightedLabelDepthLift (L : ℕ+) (j : Fin L) : E →L[ℝ] DepthResponse E := by
  let f : E →ₗ[ℝ] DepthResponse E :=
    { toFun := fun w => ⟨fun s => forcingWeight L j s • w,
        ((continuous_forcingWeight L j).comp continuous_subtype_val).smul continuous_const⟩
      map_add' := fun w v => ContinuousMap.ext fun s => smul_add _ _ _
      map_smul' := fun c w => ContinuousMap.ext fun s => by
        change forcingWeight L j s • (c • w) = c • (forcingWeight L j s • w)
        rw [smul_comm] }
  exact f.mkContinuous 1 (fun w => (ContinuousMap.norm_le _ (by positivity)).mpr fun s => by
    change ‖forcingWeight L j s • w‖ ≤ 1*‖w‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (forcingWeight_nonneg L j s)]
    exact mul_le_mul_of_nonneg_right (forcingWeight_le_one L j s) (norm_nonneg _))

@[simp] theorem weightedLabelDepthLift_apply (L : ℕ+) (j : Fin L) (w : E) (s : ResponseDepth) :
    weightedLabelDepthLift L j w s = forcingWeight L j s • w := rfl

/-- The one-label forcing as a path-space map; the input is a genuine
physical-time profile (no time normalization or resampling). -/
noncomputable def weightedLabelPathLift {T : ℝ} (L : ℕ+) (j : Fin L) :
    ResponsePath T E →L[ℝ] ResponsePath T (DepthResponse E) :=
  pathOperator (ContinuousMap.const _ (weightedLabelDepthLift L j))

@[simp] theorem weightedLabelPathLift_apply {T : ℝ} (L : ℕ+) (j : Fin L)
    (f : ResponsePath T E) (t : Icc (0:ℝ) T) (s : ResponseDepth) :
    weightedLabelPathLift L j f t s = forcingWeight L j s • f t := rfl

/-- The single-label path retains a uniform bound in both time and depth. -/
theorem weightedLabelPathLift_norm_le {T : ℝ} (L : ℕ+) (j : Fin L) (f : ResponsePath T E) :
    ‖weightedLabelPathLift L j f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
  intro t
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
  intro s
  rw [weightedLabelPathLift_apply,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (forcingWeight_nonneg L j s)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (forcingWeight_le_one L j s)).trans
    (ContinuousMap.norm_coe_le_norm f t)

section Centering
variable [CompleteSpace E] [MeasurableSpace α]

set_option maxSynthPendingDepth 3 in
/-- Centering every deterministic time evaluation gives true Bochner
centering for the one-label simultaneous time/depth forcing. -/
theorem weightedLabelPathLift_integral_eq_zero
    {T : ℝ} (L : ℕ+) (j : Fin L) (ν : Measure α) (f : α → ResponsePath T E)
    (hf : Integrable f ν) (h₀ : ∀ t, (∫ a, f a t ∂ν) = 0) :
    (∫ a, weightedLabelPathLift L j (f a) ∂ν) = 0 := by
  have he : (∫ a, f a ∂ν) = 0 := by
    ext t
    exact ((ContinuousMap.evalCLM ℝ t).integral_comp_comm hf).symm.trans (h₀ t)
  calc
    (∫ a, weightedLabelPathLift L j (f a) ∂ν) =
        weightedLabelPathLift L j (∫ a, f a ∂ν) :=
      (weightedLabelPathLift (E:=E) (T:=T) L j).integral_comp_comm hf
    _ = 0 := by rw [he,map_zero]

end Centering
end CompositionalNetwork.CLT
