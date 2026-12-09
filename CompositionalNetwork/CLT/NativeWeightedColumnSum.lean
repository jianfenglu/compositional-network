import CompositionalNetwork.CLT.NativeSamplingResponseForcing

/-! The exact physical column-sum identity (228), shared with C.12. -/
namespace CompositionalNetwork.CLT
open MeasureTheory Set
open PhysicalResponseModel
open scoped ENNReal

variable {X Z Θ : Type*} [MeasurableSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [MeasurableSpace Z]
  [NormedAddCommGroup Θ]

/-- Before applying the linear response, the scaled sum of the actual
columns is exactly the original joint physical W_L (not a second
sampler). This fixes the full path and both Hilbert norm components. -/
theorem physicalForcingOfSamplingPath_eq_nativeWeightedColumnSum
    {T : ℝ} (hT : 0 ≤ T) {ρ : Measure (X × Z)} (L : ℕ+)
    (F : Icc (0:ℝ) T → Depth → Θ → SamplingProfileSpace ρ)
    (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    (w : Fin L → Θ → PhysicalForcing T ρ)
    (hw : ∀ (j : Fin L) (a : Θ) (t : Icc (0:ℝ) T) (s : Depth),
        ((w j a) t).1 s = forcingWeight L j s • (F t (layerDepth L j) a).fst ∧
        ((w j a) t).2 s = forcingWeight L j s • (F t (layerDepth L j) a).snd)
    (a : Fin L → Θ) :
    physicalForcingOfSamplingPath (initializedPhysicalSamplingPath hT L F hF a) =
      (Real.sqrt (L.val:ℝ))⁻¹ • ∑ j, w j (a j) := by
  let fs := WithLp.fstL 2 ℝ (ForwardDataHilbert ρ) (AdjointDataHilbert ρ)
  let ps := WithLp.sndL 2 ℝ (ForwardDataHilbert ρ) (AdjointDataHilbert ρ)
  apply ContinuousMap.ext
  intro t
  apply Prod.ext
  · apply ContinuousMap.ext
    intro s
    change fs (initializedPhysicalSamplingPath hT L F hF a (t,s)) = _
    rw [initializedPhysicalSamplingPath_apply]
    simp only [initializedSamplingField,finiteSamplingField,map_smul,map_sum,
      ContinuousMap.smul_apply,ContinuousMap.sum_apply,Prod.smul_fst,Prod.fst_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact (hw j (a j) t s).1.symm
  · apply ContinuousMap.ext
    intro s
    change ps (initializedPhysicalSamplingPath hT L F hF a (t,s)) = _
    rw [initializedPhysicalSamplingPath_apply]
    simp only [initializedSamplingField,finiteSamplingField,map_smul,map_sum,
      ContinuousMap.smul_apply,ContinuousMap.sum_apply,Prod.smul_snd,Prod.snd_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact (hw j (a j) t s).2.symm

end CompositionalNetwork.CLT
