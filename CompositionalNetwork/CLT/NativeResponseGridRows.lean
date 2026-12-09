import CompositionalNetwork.CLT.NativeLayerIndexBridge
import CompositionalNetwork.CLT.NativeResponseRiemannRate

/-! Exact response-side grid equations for C.12, with identical forcing
and genuine native population readouts on the exact finite index sets. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory
open scoped ENNReal NNReal Interval BigOperators

noncomputable def nativeLayerGridDepth (L : ℕ+) (i : Fin (L.val+1)) : Depth :=
  ⟨llnDepthGrid L i,llnDepthGrid_mem_unitInterval L i⟩

@[simp] theorem nativeLayerGridDepth_left (L : ℕ+) (j : Fin L) :
    nativeLayerGridDepth L j.castSucc = layerDepth L j := rfl

@[simp] theorem nativeLayerGridDepth_last (L : ℕ+) :
    nativeLayerGridDepth L (Fin.last L.val) = responseDepthOne := by
  apply Subtype.ext
  change (L.val : ℝ)/(L.val : ℝ) = 1
  exact div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt L.pos))

@[simp] theorem nativeLayerGridDepth_zero (L : ℕ+) :
    nativeLayerGridDepth L (0 : Fin (L.val+1)) = ⟨0,le_rfl,zero_le_one⟩ := by
  apply Subtype.ext
  exact llnDepthGrid_zero L

private theorem nativeGridDepth_retag (L : ℕ+) (j : Fin (L.val+1)) :
    continuumTimeClamp zero_le_one (nativeDepthTagNode L.val j.val) = nativeLayerGridDepth L j := by
  apply Subtype.ext
  rw [nativeDepthTagNode_eq_llnDepthGrid,coe_continuumTimeClamp zero_le_one
    (llnDepthGrid_mem_unitInterval L j)]
  rfl

private theorem nativeLeftResponseRiemann_prefix_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : ℕ+) (i : Fin (L.val+1)) (f : Depth → E) :
    let c := continuumTimeClamp zero_le_one
    (∫ r in 0..(nativeLayerGridDepth L i : ℝ), f (c r)) =
      (∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => j.val < i.val),
        (L.val : ℝ)⁻¹ • f (layerDepth L j)) -
        nativeLeftResponseRiemann L.val 0 i.val (fun r => f (c r)) := by
  dsimp only
  unfold nativeLeftResponseRiemann
  have he : (∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => j.val < i.val),
      (L.val : ℝ)⁻¹ • f (layerDepth L j)) =
    ∑ j ∈ Finset.Ico 0 i.val, (L.val : ℝ)⁻¹ • f (continuumTimeClamp zero_le_one (nativeDepthTagNode L.val j)) := by
    rw [← native_sum_fin_prefix_eq_natIco _ _ (Nat.le_of_lt_succ i.isLt)]
    apply Finset.sum_congr rfl
    intro j _
    have hj : continuumTimeClamp zero_le_one (nativeDepthTagNode L.val j.val) = layerDepth L j :=
      (nativeGridDepth_retag L j.castSucc).trans (nativeLayerGridDepth_left L j)
    rw [hj]
  rw [he,nativeDepthTagNode_eq_llnDepthGrid L i]
  have hzero : nativeDepthTagNode L.val 0 = 0 := by simp [nativeDepthTagNode]
  rw [hzero]
  abel

private theorem nativeLeftResponseRiemann_suffix_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : ℕ+) (i : Fin (L.val+1)) (f : Depth → E) :
    let c := continuumTimeClamp zero_le_one
    (∫ r in (nativeLayerGridDepth L i : ℝ)..1, f (c r)) =
      (∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => i.val ≤ j.val),
        (L.val : ℝ)⁻¹ • f (layerDepth L j)) -
        nativeLeftResponseRiemann L.val i.val L.val (fun r => f (c r)) := by
  dsimp only
  unfold nativeLeftResponseRiemann
  have he : (∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => i.val ≤ j.val),
      (L.val : ℝ)⁻¹ • f (layerDepth L j)) =
    ∑ j ∈ Finset.Ico i.val L.val, (L.val : ℝ)⁻¹ • f (continuumTimeClamp zero_le_one (nativeDepthTagNode L.val j)) := by
    rw [← native_sum_fin_suffix_eq_natIco]
    apply Finset.sum_congr rfl
    intro j _
    have hj : continuumTimeClamp zero_le_one (nativeDepthTagNode L.val j.val) = layerDepth L j :=
      (nativeGridDepth_retag L j.castSucc).trans (nativeLayerGridDepth_left L j)
    rw [hj]
  rw [he,nativeDepthTagNode_eq_llnDepthGrid L i]
  have hone : nativeDepthTagNode L.val L.val = 1 := by
    change (L.val : ℝ)/(L.val : ℝ) = 1
    exact div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt L.pos))
  rw [hone]
  abel

private theorem nativeAdjointMixedRiemann_suffix_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : ℕ+) (i : Fin (L.val+1)) (A : Depth → E →L[ℝ] E) (v : Depth → E) :
    let c := continuumTimeClamp zero_le_one
    (∫ r in (nativeLayerGridDepth L i : ℝ)..1, A (c r) (v (c r))) =
      (∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => i.val ≤ j.val),
        (L.val : ℝ)⁻¹ • A (layerDepth L j) (v (nativeLayerGridDepth L j.succ))) -
        nativeAdjointMixedRiemann L.val i.val (fun r => A (c r)) (fun r => v (c r)) := by
  dsimp only
  unfold nativeAdjointMixedRiemann
  have he : (∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => i.val ≤ j.val),
      (L.val : ℝ)⁻¹ • A (layerDepth L j) (v (nativeLayerGridDepth L j.succ))) =
    ∑ j ∈ Finset.Ico i.val L.val, (L.val : ℝ)⁻¹ •
      A (continuumTimeClamp zero_le_one (nativeDepthTagNode L.val j))
        (v (continuumTimeClamp zero_le_one (nativeDepthTagNode L.val (j+1)))) := by
    rw [← native_sum_fin_suffix_eq_natIco]
    apply Finset.sum_congr rfl
    intro j _
    have hj : continuumTimeClamp zero_le_one (nativeDepthTagNode L.val j.val) = layerDepth L j :=
      (nativeGridDepth_retag L j.castSucc).trans (nativeLayerGridDepth_left L j)
    have hk : continuumTimeClamp zero_le_one (nativeDepthTagNode L.val (j.val+1)) =
        nativeLayerGridDepth L j.succ := nativeGridDepth_retag L j.succ
    rw [hj,hk]
  rw [he,nativeDepthTagNode_eq_llnDepthGrid L i]
  have hone : nativeDepthTagNode L.val L.val = 1 := by
    change (L.val : ℝ)/(L.val : ℝ) = 1
    exact div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt L.pos))
  rw [hone]
  abel

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] {φ : Z → Θ → Z}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}

set_option maxHeartbeats 1300000 in
set_option maxSynthPendingDepth 3 in
omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X]
  [BorelSpace Z] [SecondCountableTopology Z] [IsProbabilityMeasure ρ] in
/-- Finite response grid identities for use in the exact error comparison.
The original parameter primitives are supplied by C.11. -/
theorem PhysicalResponseModel.nativeTrainingResponse_gridRows
    (m : PhysicalResponseModel T ρ φ μ₀ μ z p) (hT : 0 ≤ T)
    (w : PhysicalForcing T ρ) (t : Icc (0 : ℝ) T) (L : ℕ+) (i : Fin (L.val+1))
    (hC : ∀ s : Depth, m.coeff.C t ((m.coeff.solve hT w).2 t) s =
      ∫ r in (0 : ℝ)..(s : ℝ), m.instantParameterC hT w t (continuumTimeClamp zero_le_one r))
    (hD : ∀ s : Depth, m.coeff.D t ((m.coeff.solve hT w).2 t) s =
      ∫ r in (s : ℝ)..(1 : ℝ), m.instantParameterD hT w t (continuumTimeClamp zero_le_one r)) :
    let Y := m.coeff.solve hT w
    let g := (Y.1 t).1
    let v := (Y.1 t).2
    let s := nativeLayerGridDepth L i
    let c := continuumTimeClamp zero_le_one
    let I₀ := (Finset.univ : Finset (Fin L)).filter (fun j => j.val < i.val)
    let I₁ := (Finset.univ : Finset (Fin L)).filter (fun j => i.val ≤ j.val)
    let b := (L.val : ℝ)⁻¹
    g s = (w t).1 s+
      (∑ j ∈ I₀, b • m.coeff.A t (layerDepth L j) (g (layerDepth L j)))+
      (∑ j ∈ I₀, b • m.instantParameterC hT w t (layerDepth L j))-
      nativeLeftResponseRiemann L.val 0 i.val (fun r => m.coeff.A t (c r) (g (c r)))-
      nativeLeftResponseRiemann L.val 0 i.val (fun r => m.instantParameterC hT w t (c r)) ∧
    v s = m.coeff.J (g responseDepthOne)+((w t).2 responseDepthOne-(w t).2 s)+
      (∑ j ∈ I₁, b • m.coeff.Aadj t (layerDepth L j) (v (nativeLayerGridDepth L j.succ)))+
      (∑ j ∈ I₁, b • m.cross_matrix t (layerDepth L j) (g (layerDepth L j)))+
      (∑ j ∈ I₁, b • m.instantParameterD hT w t (layerDepth L j))-
      nativeAdjointMixedRiemann L.val i.val (fun r => m.coeff.Aadj t (c r)) (fun r => v (c r))-
      nativeLeftResponseRiemann L.val i.val L.val (fun r => m.cross_matrix t (c r) (g (c r)))-
      nativeLeftResponseRiemann L.val i.val L.val (fun r => m.instantParameterD hT w t (c r)) := by
  let Y := m.coeff.solve hT w
  let g := (Y.1 t).1
  let v := (Y.1 t).2
  let s := nativeLayerGridDepth L i
  have hs := m.coeff.solve_isSolution hT w
  have hg := m.coeff.isSolution_forward_apply hT hs t s
  have hv := m.coeff.isSolution_adjoint_apply hT hs t s
  dsimp only
  refine ⟨?_,?_⟩
  · rw [hC s] at hg
    rw [nativeLeftResponseRiemann_prefix_integral L i (m.instantParameterC hT w t),
      nativeLeftResponseRiemann_prefix_integral L i (fun r => m.coeff.A t r (g r))] at hg
    change g s = _ 
    rw [hg]
    abel
  · rw [m.cross_integral,hD s] at hv
    rw [nativeAdjointMixedRiemann_suffix_integral L i (m.coeff.Aadj t) v,
      nativeLeftResponseRiemann_suffix_integral L i (fun r => m.cross_matrix t r (g r)),
      nativeLeftResponseRiemann_suffix_integral L i (m.instantParameterD hT w t)] at hv
    change v s = _
    rw [hv]
    abel

end CompositionalNetwork.CLT

