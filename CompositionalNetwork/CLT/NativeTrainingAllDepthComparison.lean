import CompositionalNetwork.CLT.NativeTrainingActualErrorComparison
import CompositionalNetwork.CLT.NativeTrainingContinuousPaths

/-! Extend the exact physical grid norm estimate to the native continuous
affine paths, with the same canonical depth moduli and parameter RMS. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter PhysicalResponseModel
open scoped ENNReal NNReal Topology BigOperators

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] [ProperSpace Θ]
variable {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
  {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
  (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
  {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
  (N : NativeFluctuationFamily T ρ hρ V φ (hReg.smooth.of_le (by decide)) z p)
  (m : PhysicalResponseModel T ρ φ μ₀ μ z p)

noncomputable def nativeTrainingJointErrorAt
    (hT : 0 ≤ T) (w : PhysicalForcing T ρ) (L : ℕ+) (a : Fin L → Θ)
    (t : Icc (0:ℝ) T) (r : Depth) : ℝ :=
  ‖nativeTrainingForwardPath hρ h hReg N L a (t,r)-((m.coeff.solve hT w).1 t).1 r‖+
  ‖nativeTrainingAdjointPath hρ h hReg N L a (t,r)-((m.coeff.solve hT w).1 t).2 r‖+
  layerRMS L (nativeTrainingParameterError hρ N m hT w L a t)

set_option maxHeartbeats 1300000 in
theorem nativeTraining_nodeBound_of_grid
    (hT : 0 ≤ T) (w : PhysicalForcing T ρ) (L : ℕ+) (a : Fin L → Θ) (D₀ η : ℝ)
    (hGrid : let g := nativeTrainingForwardError hρ h hReg N m hT w L a
      let v := nativeTrainingAdjointError hρ h hReg N m hT w L a
      let q := nativeTrainingParameterError hρ N m hT w L a
      ∀ (t : Icc (0:ℝ) T),
        layerRMS L (q t)+gridMaximum L.val (nativeGridErrorNorm L g) t+
          gridMaximum L.val (nativeGridErrorNorm L v) t ≤ D₀)
    (hDepth : ∀ (t : Icc (0:ℝ) T) (r s : Depth), |(s:ℝ)-(r:ℝ)| ≤ (L.val:ℝ)⁻¹ →
      ‖((m.coeff.solve hT w).1 t).1 s-((m.coeff.solve hT w).1 t).1 r‖ ≤ η ∧
      ‖((m.coeff.solve hT w).1 t).2 s-((m.coeff.solve hT w).1 t).2 r‖ ≤ η) :
    ∀ (t : Icc (0:ℝ) T) (r : Depth),
      nativeTrainingJointErrorAt hρ h hReg N m hT w L a t r ≤ 3*D₀+2*η := by
  let g := nativeTrainingForwardError hρ h hReg N m hT w L a
  let v := nativeTrainingAdjointError hρ h hReg N m hT w L a
  let q := nativeTrainingParameterError hρ N m hT w L a
  let Y := m.coeff.solve hT w
  have hgM (t : Icc (0:ℝ) T) (i : Fin (L.val+1)) :
      ‖g t i‖ ≤ gridMaximum L.val (nativeGridErrorNorm L g) t :=
    (nativeGridErrorNorm_at L g i t).symm.trans_le
      (Finset.le_sup' (f := fun k => nativeGridErrorNorm L g k t) (Finset.mem_range.mpr i.isLt))
  have hvM (t : Icc (0:ℝ) T) (i : Fin (L.val+1)) :
      ‖v t i‖ ≤ gridMaximum L.val (nativeGridErrorNorm L v) t :=
    (nativeGridErrorNorm_at L v i t).symm.trans_le
      (Finset.le_sup' (f := fun k => nativeGridErrorNorm L v k t) (Finset.mem_range.mpr i.isLt))
  have hnG (t : Icc (0:ℝ) T) := (norm_nonneg (g t 0)).trans (hgM t 0)
  have hnH (t : Icc (0:ℝ) T) := (norm_nonneg (v t 0)).trans (hvM t 0)
  have hnQ (t : Icc (0:ℝ) T) : 0 ≤ layerRMS L (q t) := by unfold layerRMS; positivity
  have hGD (t : Icc (0:ℝ) T) (i : Fin (L.val+1)) : ‖g t i‖ ≤ D₀ :=
    (hgM t i).trans (by linarith only [hGrid t,hnQ t,hnH t])
  have hHD (t : Icc (0:ℝ) T) (i : Fin (L.val+1)) : ‖v t i‖ ≤ D₀ :=
    (hvM t i).trans (by linarith only [hGrid t,hnQ t,hnG t])
  have hQD (t : Icc (0:ℝ) T) : layerRMS L (q t) ≤ D₀ := by
    linarith only [hGrid t,hnG t,hnH t]
  have hCL (t : Icc (0:ℝ) T) : continuumTimeClamp hT t = t :=
    Subtype.ext (coe_continuumTimeClamp hT t.property)
  have hG' (t : Icc (0:ℝ) T) (i : Fin (L.val+1)) :
      ‖nativeTrainingForwardClass hρ h hReg N t L a i-(Y.1 t).1 (nativeLayerGridDepth L i)‖ ≤ D₀ := by
    have hv := hGD t i
    simp only [g,nativeTrainingForwardError,hCL] at hv
    exact hv
  have hH' (t : Icc (0:ℝ) T) (i : Fin (L.val+1)) :
      ‖nativeTrainingAdjointClass hρ h hReg N t L a i-(Y.1 t).2 (nativeLayerGridDepth L i)‖ ≤ D₀ := by
    have hv := hHD t i
    simp only [v,nativeTrainingAdjointError,hCL] at hv
    exact hv
  intro t r
  have hState := nativeTraining_pathComparison_of_nativeGrid hρ h hReg N m hT w L a
    D₀ η hG' hH' hDepth t r
  calc
    _ ≤ (D₀+η)+(D₀+η)+D₀ := add_le_add (add_le_add hState.1 hState.2) (hQD t)
    _ = _ := by ring

end CompositionalNetwork.CLT
