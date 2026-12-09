import CompositionalNetwork.CLT.NativeTrainingActualFiniteGridSums
import CompositionalNetwork.CLT.NativeTrainingWeightedSelector
import CompositionalNetwork.CLT.NativeTrainingAllCenters
import CompositionalNetwork.CLT.NativeTrainingOriginalLocalBounds
import CompositionalNetwork.CLT.NativeTrainingTransferRows
import CompositionalNetwork.CLT.RemainderGridBudget

/-! Actual (267) and (274), obtained by cancelling the identical native
sampling path and grouping the five charged weighted population errors. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory PhysicalResponseModel
open scoped ENNReal NNReal BigOperators Interval

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] [ProperSpace Θ]
  [MeasurableSpace (Z →L[ℝ] Z)] [BorelSpace (Z →L[ℝ] Z)] [SecondCountableTopology (Z →L[ℝ] Z)]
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
set_option maxHeartbeats 2200000 in
theorem nativeTraining_actualStateErrorRows (hT : 0 ≤ T) (hMom : InitialPathMoment μ₀)
    (K₃ : ℝ≥0) (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (hZZ : ∀ q, ‖stateStatePartial φ q‖ ≤ (K : ℝ))
    (hZΘ : ∀ q, ‖parameterStatePartial φ q‖ ≤ (K : ℝ))
    (hΘΘ : ∀ q, ‖parameterParameterPartial φ q‖ ≤ (K : ℝ))
    {J₀ : ℝ} (J : NativeTrainingSampledOperators m J₀)
    (F : Icc (0:ℝ) T → Depth → Θ → SamplingProfileSpace ρ)
    (hFc : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    (hF : ∀ (t : Icc (0:ℝ) T) s a, ∃
      (hZ : MemLp (forwardSamplingProfile φ (μ t) (z t) (m.G t) s a) 2 (ρ.map Prod.fst))
      (hP : MemLp (adjointSamplingProfile φ (μ t) (z t) (p t) (m.G t) s a) 2 ρ),
      F t s a = jointSamplingProfile ρ φ (μ t) (z t) (p t) (m.G t) s a hZ hP)
    (B : ℝ) (hB : 0 ≤ B) (hFB : ∀ t s a, ‖F t s a‖ ≤ B)
    (M : ℝ)
    (S : ∀ (t : Icc (0:ℝ) T) (s r : Depth), m.NativeWeightedStateReadouts hT t s r M)
    (hC : ∀ (t : Icc (0:ℝ) T) (s : Depth) w, Continuous (fun a => m.weightedForwardParameterReadout hT t s a w))
    (hD : ∀ (t : Icc (0:ℝ) T) (s : Depth) w, Continuous (fun a => m.weightedAdjointParameterReadout hT t s a w))
    (hCB : ∀ (t : Icc (0:ℝ) T) (s : Depth) a, ‖m.weightedForwardParameterReadout hT t s a‖ ≤ M)
    (hDB : ∀ (t : Icc (0:ℝ) T) (s : Depth) a, ‖m.weightedAdjointParameterReadout hT t s a‖ ≤ M) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (L : ℕ+) (a : Fin L → Θ) (t : Icc (0:ℝ) T) (W P : ℝ), 0 ≤ W → 0 ≤ P →
      (∀ i j, nativeWeightedFiveErrorNorm m hT F hFc M S hC hD hCB hDB L t i a j ≤ W) →
      (∀ j : Fin L, let hDiff : ∀ a, Differentiable ℝ (fun z => φ z a) := fun b =>
          hφ.differentiable_one.comp (differentiable_id.prodMk (differentiable_const (c:=b)))
        1+lpNorm (forwardGridFluctuation L V φ (N.trained L t a) (z t) j.castSucc) 4 (ρ.map Prod.fst)^2+
          ‖parameterGridFluctuation L (N.trained L t a) (N.auxVector L t a) j‖^2+
          lpNorm (fun xy : X × Z =>
            adjointGridFluctuation L V φ hDiff (N.trained L t a) (p t) j.succ xy.1 xy.2) 4 ρ ^2 ≤ P) →
      let w := physicalForcingOfSamplingPath (initializedPhysicalSamplingPath hT L F hFc a)
      let Y := m.coeff.solve hT w
      let zhat := (Y.1 t).1
      let phat := (Y.1 t).2
      let qhat := m.responseRepresentative hT w t
      let q := parameterGridFluctuation L (N.trained L t a) (N.auxVector L t a)
      let s := layerDepth L
      let r := nativeLayerGridDepth L
      let g (i : Fin (L.val+1)) := nativeTrainingForwardClass hρ h hReg N t L a i-zhat (r i)
      let v (i : Fin (L.val+1)) := nativeTrainingAdjointClass hρ h hReg N t L a i-phat (r i)
      let e (j : Fin L) := q j-qhat (s j,a j)
      let b := (L.val : ℝ)⁻¹
      let cap := 3*W+(3*C₁+C₂*P)/Real.sqrt (L.val : ℝ)
      ∀ i : Fin (L.val+1),
        let pre := Finset.univ.filter (fun j : Fin L => j.val < i.val)
        let suf := Finset.univ.filter (fun j : Fin L => i.val ≤ j.val)
        (∃ RG : ForwardDataHilbert ρ, g i =
          (∑ j ∈ pre, b • J.JA t (s j) (a j) (g j.castSucc))+
          (∑ j ∈ pre, b • m.forward_parameter_matrix t (s j,a j) (e j))+RG ∧ ‖RG‖ ≤ cap) ∧
        (∃ RH : AdjointDataHilbert ρ, v i = m.coeff.J (g (Fin.last L.val))+
          (∑ j ∈ suf, b • J.JH t (s j) (a j) (v j.succ))+
          (∑ j ∈ suf, b • J.JB t (s j) (a j) (g j.castSucc))+
          (∑ j ∈ suf, b • m.adjoint_parameter_matrix t (s j,a j) (e j))+RH ∧ ‖RH‖ ≤ cap) := by
  obtain ⟨C₁,hC₁,hRiem⟩ := m.nativeSamplingResponse_riemannRate hT hρ h K hReg hMom K₃ h₃ hK₃
    hZZ hZΘ hΘΘ F hFc B hB hFB
  obtain ⟨C₂,hC₂,hLoc⟩ := nativeTraining_originalLocalBounds hρ h hReg N hT hMom m K₃ h₃ hK₃
  obtain ⟨_,_,hRead⟩ := m.nativeDepthReadoutBounds hT hρ h K hReg hMom K₃ h₃ hK₃ hZZ hZΘ hΘΘ
  have hcent := nativeTraining_allPhysicalCenters hT hρ K K₃ hReg h₃ hK₃ hZZ h m S
  refine ⟨C₁,C₂,hC₁,hC₂,?_⟩
  intro L a t W P hW hP hWeight hSize
  let s := layerDepth L
  let r := nativeLayerGridDepth L
  let c := continuumTimeClamp zero_le_one
  let b := (L.val : ℝ)⁻¹
  let δ := (Real.sqrt (L.val : ℝ))⁻¹
  let w := physicalForcingOfSamplingPath (initializedPhysicalSamplingPath hT L F hFc a)
  let Y := m.coeff.solve hT w
  let zhat := (Y.1 t).1
  let phat := (Y.1 t).2
  let qhat := m.responseRepresentative hT w t
  let G := nativeTrainingForwardClass hρ h hReg N t L a
  let H := nativeTrainingAdjointClass hρ h hReg N t L a
  let q := parameterGridFluctuation L (N.trained L t a) (N.auxVector L t a)
  let A (j : Fin L) := J.JA t (s j) (a j)
  let At (j : Fin L) := J.JH t (s j) (a j)
  let B₀ (j : Fin L) := J.JB t (s j) (a j)
  let C (j : Fin L) := m.forward_parameter_matrix t (s j,a j)
  let D (j : Fin L) := m.adjoint_parameter_matrix t (s j,a j)
  let U := C₂*P/Real.sqrt (L.val : ℝ)
  let R := C₁/Real.sqrt (L.val : ℝ)
  have hU : 0 ≤ C₂*P := by positivity
  have hδ : 0 ≤ δ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  obtain ⟨RG,RH,hRG,hRH,hRows⟩ := nativeTraining_actualFiniteGridSums hρ h hReg N m hT
    K₃ h₃ hK₃ J F hFc hF L t a
  have hRGn (j : Fin L) : ‖RG j‖ ≤ δ^3*(C₂*P) := by
    have h₀ := (hLoc t L a j).1 (RG j) (hRG j)
    exact (h₀.trans (mul_le_mul_of_nonneg_left (hSize j) (by positivity))).trans_eq (by ring)
  have hRHn (j : Fin L) : ‖RH j‖ ≤ δ^3*(C₂*P) := by
    have h₀ := (hLoc t L a j).2.1 (RH j) (hRH j)
    exact (h₀.trans (mul_le_mul_of_nonneg_left (hSize j) (by positivity))).trans_eq (by ring)
  have hV (I : Finset (Fin L)) :
      ‖∑ j ∈ I, RG j‖ ≤ U ∧ ‖∑ j ∈ I, RH j‖ ≤ U := by
    exact ⟨(norm_layerRemainder_sum_le L.pos RG I hU hRGn).trans_eq (by
        change δ*(C₂*P)=U; dsimp [U,δ,div_eq_mul_inv]; ring),
      (norm_layerRemainder_sum_le L.pos RH I hU hRHn).trans_eq (by
        change δ*(C₂*P)=U; dsimp [U,δ,div_eq_mul_inv]; ring)⟩
  obtain ⟨hWB,hWG,hWH⟩ := physicalInitializedSamplingForcing_bounds hT L F hFc B hB hFB a
  obtain ⟨_,_,_,_,_,_,_,hCprim,hDprim⟩ := hRead w (Real.sqrt (L.val : ℝ)*B) (by positivity) hWB hWG hWH t
  dsimp only
  intro i
  let pre := (Finset.univ : Finset (Fin L)).filter (fun j => j.val < i.val)
  let suf := (Finset.univ : Finset (Fin L)).filter (fun j => i.val ≤ j.val)
  let rGA := nativeLeftResponseRiemann L.val 0 i.val (fun u => m.coeff.A t (c u) (zhat (c u)))
  let rGC := nativeLeftResponseRiemann L.val 0 i.val (fun u => m.instantParameterC hT w t (c u))
  let rHA := nativeAdjointMixedRiemann L.val i.val (fun u => m.coeff.Aadj t (c u)) (fun u => phat (c u))
  let rHB := nativeLeftResponseRiemann L.val i.val L.val (fun u => m.cross_matrix t (c u) (zhat (c u)))
  let rHD := nativeLeftResponseRiemann L.val i.val L.val (fun u => m.instantParameterD hT w t (c u))
  obtain ⟨nGA,nGC,nHA,nHB,nHD⟩ := (hRiem L a t).1 i.val (Nat.le_of_lt_succ i.isLt)
  obtain ⟨wGA,wGC,wHA,wHB,wHD⟩ :=
    nativeTraining_centeredSelectorRows m hT F hFc M S hC hD hCB hDB L t i a A At B₀
      (fun j => J.forward_ae t (s j) (a j)) (fun j => J.adjoint_ae t (s j) (a j))
      (fun j => J.cross_ae t (s j) (a j)) (hcent t)
  have bounds (j : Fin 5) := hWeight i j
  have heG := (hRows i).1
  have heH := (hRows i).2
  obtain ⟨hhG,hhH⟩ := m.nativeTrainingResponse_gridRows hT w t L i hCprim hDprim
  have hn : 0 ≤ R := div_nonneg hC₁ (Real.sqrt_nonneg _)
  have hcG := nativeTraining_forwardComparisonRow pre b A C
    (fun j => G j.castSucc) (fun j => zhat (s j)) q (fun j => qhat (s j,a j))
    (fun j => m.coeff.A t (s j) (zhat (s j))) (fun j => m.instantParameterC hT w t (s j))
    (G i) (zhat (r i)) ((w t).1 (r i)) rGA rGC (∑ j ∈ pre, RG j) W R U
    heG hhG (wGA.trans_le (bounds 0)) (wGC.trans_le (bounds 1)) nGA nGC (hV pre).1
  have hcH := nativeTraining_adjointComparisonRow suf b At B₀ D m.coeff.J (G (Fin.last L.val))
    (zhat responseDepthOne) (fun j => H j.succ) (fun j => phat (r j.succ))
    (fun j => G j.castSucc) (fun j => zhat (s j)) q (fun j => qhat (s j,a j))
    (fun j => m.coeff.Aadj t (s j) (phat (r j.succ)))
    (fun j => m.cross_matrix t (s j) (zhat (s j))) (fun j => m.instantParameterD hT w t (s j))
    (H i) (phat (r i)) ((w t).2 responseDepthOne-(w t).2 (r i)) rHA rHB rHD
    (∑ j ∈ suf, RH j) W R U heH hhH (wHA.trans_le (bounds 2)) (wHB.trans_le (bounds 3))
    (wHD.trans_le (bounds 4)) nHA nHB nHD (hV suf).2
  obtain ⟨Rg,heRg,hnRg⟩ := hcG
  obtain ⟨Rh,heRh,hnRh⟩ := hcH
  have heq : 3*W+3*R+U = 3*W+(3*C₁+C₂*P)/Real.sqrt (L.val : ℝ) := by
    dsimp [R,U,div_eq_mul_inv]; ring
  have hle : 2*W+2*R+U ≤ 3*W+3*R+U := by linarith
  rw [← nativeLayerGridDepth_last L] at heRh
  exact ⟨⟨Rg,heRg,(hnRg.trans hle).trans_eq heq⟩,⟨Rh,heRh,hnRh.trans_eq heq⟩⟩

end CompositionalNetwork.CLT

