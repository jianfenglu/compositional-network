import CompositionalNetwork.CLT.NativeTrainingActualComparisonPaths
import CompositionalNetwork.CLT.RemainderGridBudget

/-! The actual local linear parameter row and its outgoing-depth residual
are bounded independently of the global state-remainder and Grönwall steps. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory PhysicalResponseModel
open scoped ENNReal NNReal Interval BigOperators

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] [ProperSpace Θ]
variable {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
  {V : X →L[ℝ] Z} {φ : Z → Θ → Z} {hφ : ContDiff ℝ 1 (Function.uncurry φ)}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
  (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
  {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
  (N : NativeFluctuationFamily T ρ hρ V φ hφ z p)
  (m : PhysicalResponseModel T ρ φ μ₀ μ z p)

set_option maxHeartbeats 900000 in
theorem nativeTraining_parameterComparisonRow
    (hT : 0 < T) (w : PhysicalForcing T ρ)
    (K₃ : ℝ≥0) (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (L : ℕ+) (a : Fin L → Θ)
    (Fbar : Icc (0:ℝ) T → Depth × Θ → (ForwardDataHilbert ρ × AdjointDataHilbert ρ) →L[ℝ] Θ)
    (hFe : ∀ t x (v : ResponseStates (ForwardDataHilbert ρ) (AdjointDataHilbert ρ)),
      m.point.f t v x = Fbar t x (v.1 x.1,v.2 x.1))
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hMbar : ∀ t x, ‖m.point.mt x t‖ ≤ C₀)
    (hFbar : ∀ t x, ‖Fbar t x‖ ≤ C₀) :
    let g := nativeTrainingForwardError hρ h hReg N m hT.le w L a
    let v := nativeTrainingAdjointError hρ h hReg N m hT.le w L a
    let q := nativeTrainingParameterError hρ N m hT.le w L a
    let u := nativeTrainingParameterErrorVelocity hρ N m hT.le w L a
    let rq := nativeTrainingFullParameterRemainder hρ N m hT.le w L a Fbar
    ∀ t ∈ Icc 0 T, ∀ j : Fin L,
      ‖u t j‖ ≤ C₀*‖q t j‖ + C₀*(gridMaximum L.val (nativeGridErrorNorm L g) t+
        gridMaximum L.val (nativeGridErrorNorm L v) t) + ‖rq t j‖ := by
  intro g v q u rq t ht j
  let c := continuumTimeClamp hT.le
  let s := layerDepth L
  have ht' : (c t : ℝ) = t := coe_continuumTimeClamp hT.le ht
  have hRow := nativeTraining_parameterErrorVelocity_row hρ h hReg N m hT w K₃ h₃ hK₃
    (c t) L a j (Fbar (c t) (s j,a j)) (hFe (c t) (s j,a j))
  -- Compare the exact outgoing/incoming native row in the actual global grid norms.
  have hg := Finset.le_sup' (f := fun k => nativeGridErrorNorm L g k t)
    (Finset.mem_range.mpr (j.castSucc.isLt))
  have hv := Finset.le_sup' (f := fun k => nativeGridErrorNorm L v k t)
    (Finset.mem_range.mpr (j.succ.isLt))
  have hGmax : ‖g t j.castSucc‖ ≤ gridMaximum L.val (nativeGridErrorNorm L g) t :=
    (nativeGridErrorNorm_at L g j.castSucc t).symm.trans_le hg
  have hHmax : ‖v t j.succ‖ ≤ gridMaximum L.val (nativeGridErrorNorm L v) t :=
    (nativeGridErrorNorm_at L v j.succ t).symm.trans_le hv
  have hrow : u t j = m.point.mt (s j,a j) (c t) (q t j)+
      Fbar (c t) (s j,a j) (g t j.castSucc,v t j.succ)+rq t j := by
    have hu : u t j = nativeTrainingParameterErrorVelocity hρ N m hT.le w L a (c t) j :=
      congrArg (fun r : ℝ => u r j) ht'.symm
    have hq : q t j = nativeTrainingParameterError hρ N m hT.le w L a (c t) j :=
      congrArg (fun r : ℝ => q r j) ht'.symm
    rw [hu,hq]
    simpa only [nativeTrainingForwardError,nativeTrainingAdjointError,nativeLayerGridDepth_left]
      using hRow
  have hM' := ((m.point.mt (s j,a j) (c t)).le_opNorm (q t j)).trans
    (mul_le_mul_of_nonneg_right (hMbar (c t) (s j,a j)) (norm_nonneg _))
  have hF' : ‖Fbar (c t) (s j,a j) (g t j.castSucc,v t j.succ)‖ ≤
      C₀*(gridMaximum L.val (nativeGridErrorNorm L g) t+
        gridMaximum L.val (nativeGridErrorNorm L v) t) := by
    refine ((Fbar (c t) (s j,a j)).le_opNorm _).trans
      (mul_le_mul (hFbar (c t) (s j,a j)) ?_ (norm_nonneg _) (zero_le_one.trans hC₀))
    rw [Prod.norm_def]
    exact (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)).trans (add_le_add hGmax hHmax)
  rw [hrow]
  exact (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hM' hF')) le_rfl)

set_option maxHeartbeats 650000 in
theorem nativeTraining_parameterResidualRMS_le
    (hT : 0 ≤ T) (w : PhysicalForcing T ρ) (L : ℕ+) (a : Fin L → Θ)
    (Fbar : Icc (0:ℝ) T → Depth × Θ → (ForwardDataHilbert ρ × AdjointDataHilbert ρ) →L[ℝ] Θ)
    (t BF CR P : ℝ) (hBF : 0 ≤ BF) (hCR : 0 ≤ CR) (hP : 0 ≤ P)
    (hF : ∀ j, ‖Fbar (continuumTimeClamp hT t) (layerDepth L j,a j)‖ ≤ BF)
    (hDepth : ∀ j, let Y := (m.coeff.solve hT w).1 (continuumTimeClamp hT t)
      ‖Y.2 (nativeLayerGridDepth L j.succ)-Y.2 (layerDepth L j)‖ ≤ CR/Real.sqrt (L.val : ℝ))
    (hRaw : ∀ j, ‖nativeTrainingParameterRemainder hρ N m (continuumTimeClamp hT t) L a j‖ ≤
      (Real.sqrt (L.val : ℝ))⁻¹*P) :
    layerRMS L (nativeTrainingFullParameterRemainder hρ N m hT w L a Fbar t) ≤
      (Real.sqrt (L.val : ℝ))⁻¹*(BF*CR+P) := by
  let rq := nativeTrainingFullParameterRemainder hρ N m hT w L a Fbar t
  let δ := (Real.sqrt (L.val : ℝ))⁻¹
  have hBS : 0 ≤ BF*CR+P := by positivity
  have hComp (j : Fin L) : ‖rq j‖ ≤ δ*(BF*CR+P) := by
    let c := continuumTimeClamp hT t
    let Y := (m.coeff.solve hT w).1 c
    let s := layerDepth L j
    let r := nativeLayerGridDepth L j.succ
    have hObj : ‖Fbar c (s,a j) (0,Y.2 r-Y.2 s)‖ ≤ BF*(CR/Real.sqrt (L.val : ℝ)) := by
      apply ((Fbar c (s,a j)).le_opNorm _).trans
      simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] using
        mul_le_mul (hF j) (hDepth j) (norm_nonneg _) hBF
    exact ((norm_add_le _ _).trans (add_le_add hObj (hRaw j))).trans_eq (by
      dsimp [δ,div_eq_mul_inv]; ring)
  exact (layerRMS_eq_sqrt L rq).trans_le (layerRemainder_rms_le L.pos (fun j => rq j) hBS hComp)

end CompositionalNetwork.CLT
