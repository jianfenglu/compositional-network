import CompositionalNetwork.CLT.NativeTrainingAdjointClass
import CompositionalNetwork.CLT.ActualSharpFluctuationDepthDefects
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Exact conversion of actual data-cell residues and their sharp budgets
to the physical L² classes. No measurability of a chosen raw defect is
added as an independent premise. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter
open scoped Interval ENNReal NNReal

theorem nativeLp_residual_norm_le
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (R : Lp E 2 μ)
    {f d : Ω → E} (hf : MemLp f 2 μ) (he : R =ᵐ[μ] f+d)
    {C : ℝ} (hC : 0 ≤ C) (hd : ∀ᵐ x ∂μ, ‖d x‖ ≤ C) :
    ‖R‖ ≤ lpNorm f 2 μ+C := by
  let U := hf.toLp f
  have hu : U =ᵐ[μ] f := hf.coeFn_toLp
  have hR : ∀ᵐ x ∂μ, ‖(R-U) x‖ ≤ C := by
    filter_upwards [Lp.coeFn_sub R U,he,hu,hd] with x hs hx hux hdx
    rw [hs,Pi.sub_apply,hx,hux,Pi.add_apply,add_sub_cancel_left]
    exact hdx
  have hD : ‖R-U‖ ≤ C := by
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hC hR
  calc
    _ = ‖(R-U)+U‖ := by rw [sub_add_cancel]
    _ ≤ ‖R-U‖+‖U‖ := norm_add_le _ _
    _ ≤ C+lpNorm f 2 μ := add_le_add hD (by rw [Lp.norm_toLp, toReal_eLpNorm hf.aestronglyMeasurable])
    _ = _ := add_comm _ _

private theorem scaledCellRemainder_exact_difference
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : ℕ+) (j : Fin L) (f : ℝ → E)
    (hf : IntervalIntegrable f volume (llnDepthGrid L j.castSucc) (llnDepthGrid L j.succ)) :
    scaledCellRemainder f (llnDepthGrid L j.castSucc) (llnDepthGrid L j.succ) (Real.sqrt (L.val : ℝ)) =
      (Real.sqrt (L.val : ℝ))⁻¹ • f (llnDepthGrid L j.castSucc) -
        Real.sqrt (L.val : ℝ) • (∫ r in llnDepthGrid L j.castSucc..llnDepthGrid L j.succ, f r) := by
  have he : Real.sqrt (L.val : ℝ)*(llnDepthGrid L j.succ-llnDepthGrid L j.castSucc) =
      (Real.sqrt (L.val : ℝ))⁻¹ := by rw [llnDepthGrid_succ_sub_castSucc,sqrtWidth_mul_inv_width]
  simpa only [sub_self,smul_zero,zero_add] using
    (scaledCellSplit f (f (llnDepthGrid L j.castSucc)) he hf).symm

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ]
  {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
  (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
  {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)

omit [BorelSpace X] [SecondCountableTopology X] [BorelSpace Z] [SecondCountableTopology Z]
  [IsProbabilityMeasure ρ] in
include h hReg in
theorem nativeTraining_scaledCell_eq_depthDefect
    (t : Icc (0 : ℝ) T) (L : ℕ+) (j : Fin L) (x : X) (y : Z) :
    scaledCellRemainder (fun r => fluctuationForwardDrift φ (μ t) (z t) r x)
        (llnDepthGrid L j.castSucc) (llnDepthGrid L j.succ) (Real.sqrt (L.val : ℝ)) =
      forwardRawGridDefect L φ (μ t) (z t) j x ∧
    scaledCellRemainder (fun r => fluctuationAdjointDrift φ (μ t) (z t) (p t) r x y)
        (llnDepthGrid L j.castSucc) (llnDepthGrid L j.succ) (Real.sqrt (L.val : ℝ)) =
      adjointRawGridDefect L φ (μ t) (z t) (p t) j x y := by
  obtain ⟨hg,hp⟩ := actualFluctuationCellIntegrable hReg h t t.property x y L j
  have he : projIcc 0 1 zero_le_one (llnDepthGrid L j.castSucc) = layerDepth L j :=
    projIcc_of_mem zero_le_one (llnDepthGrid_mem_unitInterval L j.castSucc)
  refine ⟨(scaledCellRemainder_exact_difference L j _ hg).trans ?_,
    (scaledCellRemainder_exact_difference L j _ hp).trans ?_⟩
  · rw [fluctuationForwardDrift,he,forwardRawGridDefect]
    rfl
  · rw [fluctuationAdjointDrift,he,adjointRawGridDefect]
    rfl

end CompositionalNetwork.CLT

