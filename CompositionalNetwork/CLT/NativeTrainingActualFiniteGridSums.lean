import CompositionalNetwork.CLT.NativeTrainingSumActualRows
import CompositionalNetwork.CLT.NativeTrainingSampledOperators

/-! Full exact finite native-state rows on the same data spaces and
initialized forcing as Proposition 4.3 and the five C.10 estimates. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory PhysicalResponseModel
open scoped ENNReal NNReal BigOperators Interval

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

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 1500000 in
theorem nativeTraining_actualFiniteGridSums (hT : 0 ≤ T)
    (K₃ : ℝ≥0) (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    {C : ℝ} (J : NativeTrainingSampledOperators m C)
    (F : Icc (0:ℝ) T → Depth → Θ → SamplingProfileSpace ρ)
    (hFc : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    (hF : ∀ (t : Icc (0:ℝ) T) s a, ∃
      (hZ : MemLp (forwardSamplingProfile φ (μ t) (z t) (m.G t) s a) 2 (ρ.map Prod.fst))
      (hP : MemLp (adjointSamplingProfile φ (μ t) (z t) (p t) (m.G t) s a) 2 ρ),
      F t s a = jointSamplingProfile ρ φ (μ t) (z t) (p t) (m.G t) s a hZ hP)
    (L : ℕ+) (t : Icc (0:ℝ) T) (a : Fin L → Θ) :
    let g := nativeTrainingForwardClass hρ h hReg N t L a
    let v := nativeTrainingAdjointClass hρ h hReg N t L a
    let q := parameterGridFluctuation L (N.trained L t a) (N.auxVector L t a)
    let w := physicalForcingOfSamplingPath (initializedPhysicalSamplingPath hT L F hFc a)
    let s := layerDepth L
    let r := nativeLayerGridDepth L
    let b := (L.val : ℝ)⁻¹
    let d := (Real.sqrt (L.val : ℝ))⁻¹
    let hDiff : ∀ a, Differentiable ℝ (fun z => φ z a) := fun b =>
      hφ.differentiable_one.comp (differentiable_id.prodMk (differentiable_const (c:=b)))
    let g₀ := forwardGridFluctuation L V φ (N.trained L t a) (z t)
    let v₀ := adjointGridFluctuation L V φ hDiff (N.trained L t a) (p t)
    ∃ (RG : Fin L → ForwardDataHilbert ρ) (RH : Fin L → AdjointDataHilbert ρ),
      (∀ j, RG j =ᵐ[ρ.map Prod.fst] fun x =>
        forwardTaylorRemainderRaw φ (z t (s j)) (g₀ j.castSucc) (m.G t (s j) (a j)) (q j) d x +
        scaledCellRemainder (fun r => fluctuationForwardDrift φ (μ t) (z t) r x)
          (llnDepthGrid L j.castSucc) (llnDepthGrid L j.succ) (Real.sqrt (L.val : ℝ))) ∧
      (∀ j, RH j =ᵐ[ρ] fun xy =>
        adjointTaylorRemainderRaw φ (z t (s j)) (g₀ j.castSucc) (m.G t (s j) (a j)) (q j)
          (fun xy => p t (s j) xy.1 xy.2) (fun xy => p t (r j.succ) xy.1 xy.2)
          (fun xy => v₀ j.succ xy.1 xy.2) d xy +
        scaledCellRemainder (fun r => fluctuationAdjointDrift φ (μ t) (z t) (p t) r xy.1 xy.2)
          (llnDepthGrid L j.castSucc) (llnDepthGrid L j.succ) (Real.sqrt (L.val : ℝ))) ∧
      ∀ i : Fin (L.val+1),
        let pre := Finset.univ.filter (fun j : Fin L => j.val < i.val)
        let suf := Finset.univ.filter (fun j : Fin L => i.val ≤ j.val)
        g i = (w t).1 (r i) +
          (∑ j ∈ pre, b • J.JA t (s j) (a j) (g j.castSucc)) +
          (∑ j ∈ pre, b • m.forward_parameter_matrix t (s j,a j) (q j)) +
          (∑ j ∈ pre, RG j) ∧
        v i = m.coeff.J (g (Fin.last L.val)) +((w t).2 responseDepthOne-(w t).2 (r i)) +
          (∑ j ∈ suf, b • J.JH t (s j) (a j) (v j.succ)) +
          (∑ j ∈ suf, b • J.JB t (s j) (a j) (g j.castSucc)) +
          (∑ j ∈ suf, b • m.adjoint_parameter_matrix t (s j,a j) (q j)) +
          (∑ j ∈ suf, RH j) := by
  let g := nativeTrainingForwardClass hρ h hReg N t L a
  let v := nativeTrainingAdjointClass hρ h hReg N t L a
  let q := parameterGridFluctuation L (N.trained L t a) (N.auxVector L t a)
  let W := initializedPhysicalSamplingPath hT L F hFc a
  let w := physicalForcingOfSamplingPath W
  let s := layerDepth L
  let r := nativeLayerGridDepth L
  let wg (i : Fin (L.val+1)) := (w t).1 (r i)
  let wh (i : Fin (L.val+1)) := (w t).2 (r i)
  let A (j : Fin L) := J.JA t (s j) (a j)
  let H (j : Fin L) := J.JH t (s j) (a j)
  let B (j : Fin L) := J.JB t (s j) (a j)
  let C (j : Fin L) := m.forward_parameter_matrix t (s j,a j)
  let D (j : Fin L) := m.adjoint_parameter_matrix t (s j,a j)
  choose RG hRG hRGe using fun j : Fin L =>
    nativeTrainingForwardClass_increment hρ h hReg N m F hF t L a j (A j) (J.forward_ae t (s j) (a j))
  choose RH hRH hRHe using fun j : Fin L =>
    nativeTrainingAdjointClass_increment hρ h hReg N m K₃ h₃ hK₃ F hF t L a j (H j) (B j)
      (J.adjoint_ae t (s j) (a j)) (J.cross_ae t (s j) (a j))
  have h0 : W (t,r 0)=0 := by
    change initializedPhysicalSamplingPath hT L F hFc a (t,nativeLayerGridDepth L 0) = 0
    rw [initializedPhysicalSamplingPath_apply,nativeLayerGridDepth_zero]
    change finiteSamplingField L (fun t i => F t (s i)) (fun i (a : Fin L → Θ) => a i) t 0 a = 0
    have hz (j : Fin L) : forcingWeight L j 0=0 :=
      forcingWeight_eq_zero_of_le _ _ (llnDepthGrid_mem_unitInterval L j.castSucc).1
    simp [finiteSamplingField,hz]
  have hwg : wg 0 = 0 := congrArg (fun z : SamplingProfileSpace ρ => z.fst) h0
  obtain ⟨hg0,hv1⟩ := nativeTrainingDataClass_boundaries hρ h hReg N m t L a
  have hG' (j : Fin L) :
      g j.succ-g j.castSucc=wg j.succ-wg j.castSucc+
        (L.val:ℝ)⁻¹ • (A j (g j.castSucc)+C j (q j))+RG j := by
    have hW := (nativePhysicalForcing_layer_increment hT L F hFc a t j).1
    change wg j.succ-wg j.castSucc = _ at hW
    rw [hW]
    exact hRG j
  have hH' (j : Fin L) :
      v j.castSucc-v j.succ=wh j.succ-wh j.castSucc+
        (L.val:ℝ)⁻¹ • (H j (v j.succ)+B j (g j.castSucc)+D j (q j))+RH j := by
    have hW := (nativePhysicalForcing_layer_increment hT L F hFc a t j).2
    change wh j.succ-wh j.castSucc = _ at hW
    rw [hW]
    exact hRH j
  refine ⟨RG,RH,hRGe,hRHe,?_⟩
  intro i
  have hh := nativeTraining_sum_actualRows L g v q wg wh A C H B D m.coeff.J RG RH
    hg0 hwg hv1 hG' hH' i
  have hl : wh (Fin.last L.val) = (w t).2 responseDepthOne := by
    change (w t).2 (nativeLayerGridDepth L (Fin.last L.val)) = _
    rw [nativeLayerGridDepth_last]
  simpa only [hl] using hh

end CompositionalNetwork.CLT

