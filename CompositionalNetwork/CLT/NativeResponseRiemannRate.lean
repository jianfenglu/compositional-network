import CompositionalNetwork.CLT.PhysicalNativeResponseDepthBounds
import CompositionalNetwork.CLT.NativeSamplingResponseForcing
import CompositionalNetwork.CLT.NativeTaggedResponseRiemann

/-! Lemma C.9, actual native C.11 rates. The five sums use the left averaged
rows, with the exactly printed right H tag in the A-transpose suffix. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory
open scoped Interval ENNReal NNReal BigOperators

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable {T : ℝ} (hT : 0 ≤ T) {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ]
  (hρ : IsCompact ρ.support) {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
  (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
  (K : ℝ≥0) (hReg : ContinuumResidualRegularity φ K)
  (m : PhysicalResponseModel T ρ φ μ₀ μ z p)

noncomputable def nativeAdjointMixedRiemann
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L k : ℕ) (A : ℝ → E →L[ℝ] E) (H : ℝ → E) : E :=
  (∑ j ∈ Finset.Ico k L, (L : ℝ)⁻¹ •
    A (nativeDepthTagNode L j) (H (nativeDepthTagNode L (j+1)))) -
      ∫ s in nativeDepthTagNode L k..nativeDepthTagNode L L, A s (H s)

noncomputable def nativeLeftResponseRiemann
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L a b : ℕ) (f : ℝ → E) : E :=
  (∑ j ∈ Finset.Ico a b, (L : ℝ)⁻¹ • f (nativeDepthTagNode L j)) -
    ∫ s in nativeDepthTagNode L a..nativeDepthTagNode L b, f s

private theorem nativeAmbient_depthAbsBound
    {E : Type*} [NormedAddCommGroup E] {F : Depth → E} {A : ℝ}
    (hF : ∀ r s : Depth, ‖F s-F r‖ ≤ A*|(s : ℝ)-(r : ℝ)|) :
    ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖F (continuumTimeClamp zero_le_one r)-F (continuumTimeClamp zero_le_one s)‖ ≤ A*|r-s| := by
  intro r hr s hs
  have h := hF (continuumTimeClamp zero_le_one s) (continuumTimeClamp zero_le_one r)
  simpa only [coe_continuumTimeClamp zero_le_one hr,coe_continuumTimeClamp zero_le_one hs] using h

set_option maxHeartbeats 1000000 in
set_option maxSynthPendingDepth 3 in
include hρ h hReg in
/-- Per-row bound for (245) and both pairwise depth moduli (246). Taking the
five finite maxima and the two suprema multiplies C by at most five/two. 
The result is deterministic for every admitted tuple of actual sampled labels. -/
theorem PhysicalResponseModel.nativeSamplingResponse_riemannRate
    (hMom : InitialPathMoment μ₀)
    (K₃ : ℝ≥0) (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (hZZ : ∀ q, ‖stateStatePartial φ q‖ ≤ (K : ℝ))
    (hZΘ : ∀ q, ‖parameterStatePartial φ q‖ ≤ (K : ℝ))
    (hΘΘ : ∀ q, ‖parameterParameterPartial φ q‖ ≤ (K : ℝ))
    (F : Icc (0 : ℝ) T → Depth → Θ → SamplingProfileSpace ρ)
    (hF : Continuous (fun x : (Icc (0 : ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    (B : ℝ) (hB : 0 ≤ B) (hFB : ∀ t s a, ‖F t s a‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ+) (a : Fin L → Θ) (t : Icc (0 : ℝ) T),
      let c := continuumTimeClamp zero_le_one
      let w := physicalForcingOfSamplingPath (initializedPhysicalSamplingPath hT L F hF a)
      let g := ((m.coeff.solve hT w).1 t).1
      let v := ((m.coeff.solve hT w).1 t).2
      let cap := C / Real.sqrt (L.val : ℝ)
      (∀ k : ℕ, k ≤ L.val →
        ‖nativeLeftResponseRiemann L.val 0 k (fun r => m.coeff.A t (c r) (g (c r)))‖ ≤ cap ∧
        ‖nativeLeftResponseRiemann L.val 0 k (fun r => m.instantParameterC hT w t (c r))‖ ≤ cap ∧
        ‖nativeAdjointMixedRiemann L.val k (fun r => m.coeff.Aadj t (c r)) (fun r => v (c r))‖ ≤ cap ∧
        ‖nativeLeftResponseRiemann L.val k L.val (fun r => m.cross_matrix t (c r) (g (c r)))‖ ≤ cap ∧
        ‖nativeLeftResponseRiemann L.val k L.val (fun r => m.instantParameterD hT w t (c r))‖ ≤ cap) ∧
      (∀ r s : Depth, |(s : ℝ)-(r : ℝ)| ≤ (L.val : ℝ)⁻¹ →
        ‖g s-g r‖ ≤ cap ∧ ‖v s-v r‖ ≤ cap) := by
  obtain ⟨A0,hA0,hSl⟩ := m.nativeDepthReadoutBounds hT hρ h K hReg hMom K₃ h₃ hK₃ hZZ hZΘ hΘΘ
  obtain ⟨_,_,hAadj,_,_⟩ := m.exactStateAA_geometry hT hρ h K hReg hMom
  let C : ℝ := ((K : ℝ)+1)*A0*B
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro L a t
  let c := continuumTimeClamp zero_le_one
  let w := physicalForcingOfSamplingPath (initializedPhysicalSamplingPath hT L F hF a)
  let g := ((m.coeff.solve hT w).1 t).1
  let v := ((m.coeff.solve hT w).1 t).2
  let N := Real.sqrt (L.val : ℝ)*B
  let A := A0*N
  have hL : L.val ≠ 0 := Nat.ne_of_gt L.pos
  have hLr : 0 < (L.val : ℝ) := Nat.cast_pos.mpr L.pos
  have hsL : 0 < Real.sqrt (L.val : ℝ) := Real.sqrt_pos.mpr hLr
  have hN : 0 ≤ N := by positivity
  have hA : 0 ≤ A := by positivity
  have hc : Continuous c := continuous_continuumTimeClamp zero_le_one
  obtain ⟨hW,hWG,hWH⟩ := physicalInitializedSamplingForcing_bounds hT L F hF B hB hFB a
  obtain ⟨hG,hH,hGA,hHA,hHB,hGC,hHD,_,_⟩ := hSl w N hN hW hWG hWH t
  have hmul (Z : ℝ) :
      (Z*N)*(L.val : ℝ)⁻¹ = (Z*B)/Real.sqrt (L.val : ℝ) := by
    dsimp [N]
    have e : (L.val : ℝ) = (Real.sqrt (L.val : ℝ))^2 := (Real.sq_sqrt hLr.le).symm
    rw [e]
    rw [Real.sqrt_sq hsL.le]
    field_simp
  have hone : A*(L.val : ℝ)⁻¹ ≤ C/Real.sqrt (L.val : ℝ) := by
    change (A0*N)*(L.val : ℝ)⁻¹ ≤ _
    rw [hmul]
    apply div_le_div_of_nonneg_right _ hsL.le
    dsimp [C]; nlinarith only [mul_nonneg (mul_nonneg K.coe_nonneg hA0) hB]
  have htwo : ((K : ℝ)*A+A)*(L.val : ℝ)⁻¹ = C/Real.sqrt (L.val : ℝ) := by
    have harg : (K : ℝ)*A+A = (((K : ℝ)+1)*A0)*N := by dsimp [A]; ring
    rw [harg, hmul]
  have hGA' : Continuous (fun s : Depth => m.coeff.A t s (g s)) :=
    (m.coeff.A t).continuous.clm_apply g.continuous
  have hHA' : Continuous (fun s : ℝ => m.coeff.Aadj t (c s)) :=
    (m.coeff.Aadj t).continuous.comp hc
  have hHB' : Continuous (fun s : Depth => m.cross_matrix t s (g s)) :=
    (m.cross_matrix t).continuous.clm_apply g.continuous
  have hGC' : Continuous (m.instantParameterC hT w t) := continuous_of_subtype_abs_lipschitz hA hGC
  have hHD' : Continuous (m.instantParameterD hT w t) := continuous_of_subtype_abs_lipschitz hA hHD
  dsimp only
  constructor
  · intro k hk
    exact ⟨(nativeRiemann_left_depthLipschitz L.val hL 0 k (Nat.zero_le k) hk _
              (hGA'.comp hc) A hA (nativeAmbient_depthAbsBound hGA)).trans hone,
      (nativeRiemann_left_depthLipschitz L.val hL 0 k (Nat.zero_le k) hk _
              (hGC'.comp hc) A hA (nativeAmbient_depthAbsBound hGC)).trans hone,
      (nativeRiemann_mixedAdjoint_depthLipschitz L.val hL k L.val hk le_rfl _ _
              hHA' (v.continuous.comp hc) K A A K.coe_nonneg hA hA
              (fun r _ => hAadj t (c r)) (nativeAmbient_depthAbsBound hH) (nativeAmbient_depthAbsBound hHA)).trans_eq htwo,
      (nativeRiemann_left_depthLipschitz L.val hL k L.val hk le_rfl _
              (hHB'.comp hc) A hA (nativeAmbient_depthAbsBound hHB)).trans hone,
      (nativeRiemann_left_depthLipschitz L.val hL k L.val hk le_rfl _
              (hHD'.comp hc) A hA (nativeAmbient_depthAbsBound hHD)).trans hone⟩
  · intro r s hrs
    have hp := (mul_le_mul_of_nonneg_left hrs hA).trans hone
    exact ⟨(hG r s).trans hp, (hH r s).trans hp⟩

end CompositionalNetwork.CLT
