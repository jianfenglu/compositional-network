import CompositionalNetwork.CLT.NativeTrainingDepthAffine
import CompositionalNetwork.CLT.NativeTrainingDataContinuity

/-! The literal continuous C([0,T]×[0,1]) C.12 trajectories and
their deterministic extension from the native width grid. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory PhysicalResponseModel
open scoped ENNReal NNReal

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

set_option maxHeartbeats 850000 in
noncomputable def nativeTrainingForwardPath (L : ℕ+) (a : Fin L → Θ) :
    C((Icc (0:ℝ) T)×Depth, ForwardDataHilbert ρ) := by
  let f (t : Icc (0:ℝ) T) := nativeTrainingForwardClass hρ h hReg N t L a
  have hf (i : Fin (L.val+1)) : Continuous (fun t => f t i) :=
    (nativeTrainingDataClasses_continuous hρ h hReg N L a i).1
  exact ⟨fun q => nativeTrainingDepthAffine L (f q.1) q.2,
    nativeTrainingDepthAffine_continuous (E:=ForwardDataHilbert ρ) (A:=Icc (0:ℝ) T) L f hf⟩

set_option maxHeartbeats 850000 in
noncomputable def nativeTrainingAdjointPath (L : ℕ+) (a : Fin L → Θ) :
    C((Icc (0:ℝ) T)×Depth, AdjointDataHilbert ρ) := by
  let f (t : Icc (0:ℝ) T) := nativeTrainingAdjointClass hρ h hReg N t L a
  have hf (i : Fin (L.val+1)) : Continuous (fun t => f t i) :=
    (nativeTrainingDataClasses_continuous hρ h hReg N L a i).2
  exact ⟨fun q => nativeTrainingDepthAffine L (f q.1) q.2,
    nativeTrainingDepthAffine_continuous (E:=AdjointDataHilbert ρ) (A:=Icc (0:ℝ) T) L f hf⟩

set_option maxHeartbeats 650000 in
/-- Final Step 7 at all continuous depths, with the genuine piecewise
affine original finite paths and the true calibrated C.11 modulus. -/
theorem nativeTraining_pathComparison_of_nativeGrid
    (hT : 0 ≤ T) (w : PhysicalForcing T ρ) (L : ℕ+) (a : Fin L → Θ)
    (D η : ℝ)
    (hG : ∀ t (i : Fin (L.val+1)), ‖nativeTrainingForwardClass hρ h hReg N t L a i-
       ((m.coeff.solve hT w).1 t).1 (nativeLayerGridDepth L i)‖ ≤ D)
    (hH : ∀ t (i : Fin (L.val+1)), ‖nativeTrainingAdjointClass hρ h hReg N t L a i-
       ((m.coeff.solve hT w).1 t).2 (nativeLayerGridDepth L i)‖ ≤ D)
    (hη : ∀ t (r s : Depth), |(s:ℝ)-(r:ℝ)| ≤ (L.val:ℝ)⁻¹ →
      ‖((m.coeff.solve hT w).1 t).1 s-((m.coeff.solve hT w).1 t).1 r‖ ≤ η ∧
      ‖((m.coeff.solve hT w).1 t).2 s-((m.coeff.solve hT w).1 t).2 r‖ ≤ η) :
    ∀ t s,
      ‖nativeTrainingForwardPath hρ h hReg N L a (t,s)-((m.coeff.solve hT w).1 t).1 s‖ ≤ D+η ∧
      ‖nativeTrainingAdjointPath hρ h hReg N L a (t,s)-((m.coeff.solve hT w).1 t).2 s‖ ≤ D+η := by
  intro t s
  let Y := m.coeff.solve hT w
  exact ⟨nativeTrainingDepthAffine_error_le L _ (Y.1 t).1 (hG t) (fun r s hs => (hη t r s hs).1) s,
    nativeTrainingDepthAffine_error_le L _ (Y.1 t).2 (hH t) (fun r s hs => (hη t r s hs).2) s⟩

end CompositionalNetwork.CLT

