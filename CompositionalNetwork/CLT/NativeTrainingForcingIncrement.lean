import CompositionalNetwork.CLT.NativeSamplingResponseForcing
import CompositionalNetwork.CLT.SamplingGridForcing

/-! Exact common initialization forcing at every layer of C.12, in each
of the original two data spaces. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory
open scoped ENNReal NNReal

variable {X Z Θ : Type*} [MeasurableSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [MeasurableSpace Z]
  [NormedAddCommGroup Θ]
variable {T : ℝ} {ρ : Measure (X × Z)}

noncomputable def nativeTrainingDepth (L : ℕ+) (k : Fin (L.val+1)) : Depth :=
  ⟨llnDepthGrid L k,llnDepthGrid_mem_unitInterval L k⟩

/-- Exact C.7 noise increment after reusing the same input path in the
physical comparison. The suffix has incoming/outgoing endpoints specified. -/
theorem nativePhysicalForcing_layer_increment
    (hT : 0 ≤ T) (L : ℕ+)
    (F : Icc (0 : ℝ) T → Depth → Θ → SamplingProfileSpace ρ)
    (hF : Continuous (fun x : (Icc (0 : ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    (a : Fin L → Θ) (t : Icc (0 : ℝ) T) (j : Fin L) :
    let w := physicalForcingOfSamplingPath (initializedPhysicalSamplingPath hT L F hF a)
    let s := nativeTrainingDepth L j.castSucc
    let q := nativeTrainingDepth L j.succ
    ((w t).1 q-(w t).1 s =
      (Real.sqrt (L.val : ℝ))⁻¹ • (F t (layerDepth L j) (a j)).fst) ∧
    ((w t).2 q-(w t).2 s =
      (Real.sqrt (L.val : ℝ))⁻¹ • (F t (layerDepth L j) (a j)).snd) := by
  let W := initializedPhysicalSamplingPath hT L F hF a
  let s := nativeTrainingDepth L j.castSucc
  let q := nativeTrainingDepth L j.succ
  have h : W (t,q)-W (t,s) =
      (Real.sqrt (L.val : ℝ))⁻¹ • F t (layerDepth L j) (a j) := by
    rw [initializedPhysicalSamplingPath_apply,initializedPhysicalSamplingPath_apply]
    exact finiteSamplingField_grid_sub L (fun u i => F u (layerDepth L i)) (fun i (b : Fin L → Θ) => b i) t a j
  exact ⟨congrArg (fun v : SamplingProfileSpace ρ => v.fst) h,
    congrArg (fun v : SamplingProfileSpace ρ => v.snd) h⟩

end CompositionalNetwork.CLT
