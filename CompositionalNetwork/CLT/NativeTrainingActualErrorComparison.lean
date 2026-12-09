import CompositionalNetwork.CLT.NativeTrainingActualStateErrorRows
import CompositionalNetwork.CLT.NativeTrainingActualComparisonParameter
import CompositionalNetwork.CLT.NativeTrainingActualComparisonBudget

/-! Combining the strictly checked native state, parameter and scalar grid rows. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory PhysicalResponseModel
open scoped ENNReal NNReal Interval BigOperators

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
set_option maxHeartbeats 1600000 in
theorem nativeTraining_actualErrorComparison (hT : 0 < T) (hMom : InitialPathMoment μ₀)
    (K₃ : ℝ≥0) (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (hZZ : ∀ q, ‖stateStatePartial φ q‖ ≤ (K : ℝ))
    (hZΘ : ∀ q, ‖parameterStatePartial φ q‖ ≤ (K : ℝ))
    (hΘΘ : ∀ q, ‖parameterParameterPartial φ q‖ ≤ (K : ℝ))
    (F : Icc (0:ℝ) T → Depth → Θ → SamplingProfileSpace ρ)
    (hFc : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    (hF : ∀ (t : Icc (0:ℝ) T) s a, ∃
      (hZ : MemLp (forwardSamplingProfile φ (μ t) (z t) (m.G t) s a) 2 (ρ.map Prod.fst))
      (hP : MemLp (adjointSamplingProfile φ (μ t) (z t) (p t) (m.G t) s a) 2 ρ),
      F t s a = jointSamplingProfile ρ φ (μ t) (z t) (p t) (m.G t) s a hZ hP)
    (B : ℝ) (hB : 0 ≤ B) (hFB : ∀ t s a, ‖F t s a‖ ≤ B)
    (M : ℝ)
    (S : ∀ (t : Icc (0:ℝ) T) (s r : Depth), m.NativeWeightedStateReadouts hT.le t s r M)
    (hC : ∀ (t : Icc (0:ℝ) T) (s : Depth) w, Continuous (fun a => m.weightedForwardParameterReadout hT.le t s a w))
    (hD : ∀ (t : Icc (0:ℝ) T) (s : Depth) w, Continuous (fun a => m.weightedAdjointParameterReadout hT.le t s a w))
    (hCB : ∀ (t : Icc (0:ℝ) T) (s : Depth) a, ‖m.weightedForwardParameterReadout hT.le t s a‖ ≤ M)
    (hDB : ∀ (t : Icc (0:ℝ) T) (s : Depth) a, ‖m.weightedAdjointParameterReadout hT.le t s a‖ ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ+) (a : Fin L → Θ) (W P : ℝ), 0 ≤ W → 0 ≤ P →
      (∀ t i j, nativeWeightedFiveErrorNorm m hT.le F hFc M S hC hD hCB hDB L t i a j ≤ W) →
      (∀ (t : Icc (0:ℝ) T) (j : Fin L),
        1+lpNorm (forwardGridFluctuation L V φ (N.trained L t a) (z t) j.castSucc) 4 (ρ.map Prod.fst)^2+
          ‖parameterGridFluctuation L (N.trained L t a) (N.auxVector L t a) j‖^2+
          lpNorm (fun xy : X × Z =>
            adjointGridFluctuation L V φ (fun b => hφ.differentiable_one.comp
              (differentiable_id.prodMk (differentiable_const (c:=b))))
              (N.trained L t a) (p t) j.succ xy.1 xy.2) 4 ρ ^2 ≤ P) →
      let w := physicalForcingOfSamplingPath (initializedPhysicalSamplingPath hT.le L F hFc a)
      let g := nativeTrainingForwardError hρ h hReg N m hT.le w L a
      let v := nativeTrainingAdjointError hρ h hReg N m hT.le w L a
      let q := nativeTrainingParameterError hρ N m hT.le w L a
      ∀ t ∈ Icc 0 T,
        layerRMS L (q t) + gridMaximum L.val (nativeGridErrorNorm L g) t +
          gridMaximum L.val (nativeGridErrorNorm L v) t ≤
        C*(W+(1+P)/Real.sqrt (L.val : ℝ)) := by
  obtain ⟨J₀,hJ₀,⟨J⟩⟩ := nativeTraining_sampledOperators_exists hT.le hρ K K₃ hReg h₃ hK₃ hZZ hZΘ h m
  obtain ⟨BM,_,BF,_,Fbar,hMbar,_,hFbar,_,hFe⟩ := m.exactParameterMF_geometry hT.le hρ h K hReg K₃
    h₃ hK₃ hΘΘ hZΘ
  obtain ⟨C₁,C₂,hC₁,hC₂,hState⟩ := nativeTraining_actualStateErrorRows hρ h hReg N m hT.le hMom
    K₃ h₃ hK₃ hZZ hZΘ hΘΘ J F hFc hF B hB hFB M S hC hD hCB hDB
  obtain ⟨CR,hCR,hDpt⟩ := m.nativeSamplingResponse_riemannRate hT.le hρ h K hReg hMom K₃ h₃ hK₃
    hZZ hZΘ hΘΘ F hFc B hB hFB
  obtain ⟨CP,hCP,hRp⟩ := nativeTraining_originalLocalBounds hρ h hReg N hT.le hMom m K₃ h₃ hK₃
  let C₀ : ℝ := J₀+BM+BF
  have hC₀ : 1 ≤ C₀ := by dsimp only [C₀]; linarith only [hJ₀,BM.coe_nonneg,BF.coe_nonneg]
  let A := Real.exp C₀*(C₀+1)
  let D := Real.exp C₀*(1+C₀)*(A+1)
  let E := ((1+A+D)*Real.exp (C₀*(1+A+D)*T))
  let Btot := 3+3*C₁+C₂+CP+(BF:ℝ)*CR
  have hBtot : 0 < Btot := by dsimp [Btot]; positivity
  have hE : 0 < E := by dsimp [E,D,A]; positivity
  refine ⟨E*Btot,mul_pos hE hBtot,?_⟩
  intro L a W P hW hP hWtd hSize
  let c := continuumTimeClamp hT.le
  let s := layerDepth L
  let r := nativeLayerGridDepth L
  let b := (L.val : ℝ)⁻¹
  let δ := (Real.sqrt (L.val : ℝ))⁻¹
  let w := physicalForcingOfSamplingPath (initializedPhysicalSamplingPath hT.le L F hFc a)
  let Y := m.coeff.solve hT.le w
  let g := nativeTrainingForwardError hρ h hReg N m hT.le w L a
  let v := nativeTrainingAdjointError hρ h hReg N m hT.le w L a
  let q := nativeTrainingParameterError hρ N m hT.le w L a
  let u := nativeTrainingParameterErrorVelocity hρ N m hT.le w L a
  let JA (t : ℝ) (j : Fin L) := J.JA (c t) (s j) (a j)
  let JH (t : ℝ) (j : Fin L) := J.JH (c t) (s j) (a j)
  let JB (t : ℝ) (j : Fin L) := J.JB (c t) (s j) (a j)
  let JC (t : ℝ) (j : Fin L) := m.forward_parameter_matrix (c t) (s j,a j)
  let JD (t : ℝ) (j : Fin L) := m.adjoint_parameter_matrix (c t) (s j,a j)
  let KG (t : ℝ) (i : Fin (L.val+1))
      (g₀ : Fin (L.val+1) → ForwardDataHilbert ρ) (q₀ : Fin L → Θ) :=
    (∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < i.val), b • JA t j (g₀ j.castSucc))+
    (∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < i.val), b • JC t j (q₀ j))
  let KH (t : ℝ) (i : Fin (L.val+1))
      (g₀ : Fin (L.val+1) → ForwardDataHilbert ρ)
      (v₀ : Fin (L.val+1) → AdjointDataHilbert ρ) (q₀ : Fin L → Θ) :=
    m.coeff.J (g₀ (Fin.last L.val))+
    (∑ j ∈ Finset.univ.filter (fun j : Fin L => i.val ≤ j.val), b • JH t j (v₀ j.succ))+
    (∑ j ∈ Finset.univ.filter (fun j : Fin L => i.val ≤ j.val), b • JB t j (g₀ j.castSucc))+
    (∑ j ∈ Finset.univ.filter (fun j : Fin L => i.val ≤ j.val), b • JD t j (q₀ j))
  let subG (t : ℝ) (i : Fin (L.val+1)) := KG t i (g t) (fun j => q t j)
  let subH (t : ℝ) (i : Fin (L.val+1)) := KH t i (g t) (v t) (fun j => q t j)
  let RG (t : ℝ) (i : Fin (L.val+1)) := g t i-subG t i
  let RH (t : ℝ) (i : Fin (L.val+1)) := v t i-subH t i
  let rq := nativeTrainingFullParameterRemainder hρ N m hT.le w L a Fbar
  let ε := 3*W + δ*(3*C₁+(C₂+CP)*P+(BF:ℝ)*CR)
  have hd : 0 ≤ δ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  obtain ⟨hε,hε₁',hε₂,hLinear'⟩ := nativeTraining_comparisonBudget
    hW hP hC₁ hC₂ hCP BF.coe_nonneg hCR hd
  have hε₁ : 3*W+(3*C₁+C₂*P)/Real.sqrt (L.val : ℝ) ≤ ε := by
    calc
      _ = 3*W+δ*(3*C₁+C₂*P) := by dsimp only [δ,div_eq_mul_inv]; ring
      _ ≤ ε := hε₁' 
  have hca i := nativeTrainingForwardError_continuous hρ h hReg N m hT.le w L a i
  have hch i := nativeTrainingAdjointError_continuous hρ h hReg N m hT.le w L a i
  obtain ⟨hq,hu,hFTC⟩ := nativeTraining_parameterError_integrated hρ h hReg N m hT.le w L a
  have hTm (g : ForwardDataHilbert ρ) : ‖m.coeff.J g‖ ≤ ‖g‖ := by
    rw [m.terminal_lift,norm_terminalDataLift]
  have hOps (t : ℝ) (_ : t ∈ Icc 0 T) (j : Fin L) :
      ‖JA t j‖ ≤ C₀ ∧ ‖JC t j‖ ≤ C₀ ∧ ‖JH t j‖ ≤ C₀ ∧ ‖JB t j‖ ≤ C₀ ∧ ‖JD t j‖ ≤ C₀ := by
    have h0 : J₀ ≤ C₀ := by dsimp only [C₀]; linarith only [hJ₀,BM.coe_nonneg,BF.coe_nonneg]
    obtain ⟨a,b,c,d,e⟩ := J.bound (c t) (s j) (a j)
    exact ⟨a.trans h0,b.trans h0,c.trans h0,d.trans h0,e.trans h0⟩
  have hR (t : ℝ) (_ : t ∈ Icc 0 T) :
      (∀ i, ‖RG t i‖ ≤ ε ∧ ‖RH t i‖ ≤ ε) ∧ layerRMS L (rq t) ≤ ε := by
    constructor
    · intro i
      obtain ⟨⟨u,hu,hn⟩,⟨Rhs,hv,hm⟩⟩ := hState L a (c t) W P hW hP (hWtd (c t)) (hSize (c t)) i
      let g₀ (k : Fin (L.val+1)) :=
        nativeTrainingForwardClass hρ h hReg N (c t) L a k-(Y.1 (c t)).1 (r k)
      let v₀ (k : Fin (L.val+1)) :=
        nativeTrainingAdjointClass hρ h hReg N (c t) L a k-(Y.1 (c t)).2 (r k)
      let q₀ (j : Fin L) :=
        parameterGridFluctuation L (N.trained L (c t) a) (N.auxVector L (c t) a) j-
          m.responseRepresentative hT.le w (c t) (s j,a j)
      have hg₀ : g t=g₀ := rfl
      have hv₀ : v t=v₀ := rfl
      have hq₀ : (fun j => q t j)=q₀ := by
        funext j
        change nativeTrainingParameterError hρ N m hT.le w L a t j=q₀ j
        simp only [nativeTrainingParameterError_apply,nativeParameterErrorAt,nativeFiniteParameterAt,
          PhysicalResponseModel.responseRepresentative,q₀,c,s]
      have hSubG : subG t i=KG t i g₀ q₀ := by
        change KG t i (g t) (fun j => q t j)=_
        rw [hg₀,hq₀]
      have hSubH : subH t i=KH t i g₀ v₀ q₀ := by
        change KH t i (g t) (v t) (fun j => q t j)=_
        rw [hg₀,hv₀,hq₀]
      have hRawG : g₀ i=KG t i g₀ q₀+u := hu
      have hRawH : v₀ i=KH t i g₀ v₀ q₀+Rhs := by
        dsimp only [KH,v₀,g₀,q₀,Y,w,c,s,r,b,JH,JB,JD]
        exact hv
      have hg : g t i=subG t i+u :=
        (congrFun hg₀ i).trans (hRawG.trans (congrArg (fun S => S+u) hSubG.symm))
      have hh : v t i=subH t i+Rhs :=
        (congrFun hv₀ i).trans (hRawH.trans (congrArg (fun S => S+Rhs) hSubH.symm))
      have hRg : RG t i=u := (sub_eq_iff_eq_add).2 (hg.trans (add_comm _ _))
      have hRh : RH t i=Rhs := (sub_eq_iff_eq_add).2 (hh.trans (add_comm _ _))
      rw [hRg,hRh]
      exact ⟨hn.trans hε₁,hm.trans hε₁⟩
    · have hRaw (j : Fin L) :
          ‖nativeTrainingParameterRemainder hρ N m (c t) L a j‖ ≤ δ*(CP*P) := by
        have hQn := (hRp (c t) L a j).2.2
        exact (hQn.trans (mul_le_mul_of_nonneg_left (hSize (c t) j) (by positivity))).trans_eq
          (by ring)
      have hPdepth (j : Fin L) :
          ‖(Y.1 (c t)).2 (r j.succ)-(Y.1 (c t)).2 (s j)‖ ≤ CR/Real.sqrt (L.val : ℝ) := by
        have hs : |(r j.succ : ℝ)-(s j : ℝ)| ≤ (L.val : ℝ)⁻¹ := by
          change |llnDepthGrid L j.succ-llnDepthGrid L j.castSucc| ≤ _
          rw [llnDepthGrid_succ_sub_castSucc,abs_of_nonneg (by positivity)]
        exact ((hDpt L a (c t)).2 (s j) (r j.succ) hs).2
      exact (nativeTraining_parameterResidualRMS_le hρ N m hT.le w L a Fbar t
        (BF:ℝ) CR (CP*P) BF.coe_nonneg hCR (by positivity)
        (fun j => hFbar (c t) (s j,a j)) hPdepth hRaw).trans hε₂
  have hGEq (t : ℝ) (_ : t ∈ Icc 0 T) (i : Fin (L.val+1)) :
      g t i = subG t i+RG t i :=
    (sub_add_cancel (g t i) (subG t i)).symm.trans (add_comm _ _)
  have hHEq (t : ℝ) (_ : t ∈ Icc 0 T) (i : Fin (L.val+1)) :
      v t i = subH t i+RH t i :=
    (sub_add_cancel (v t i) (subH t i)).symm.trans (add_comm _ _)
  have hM₀ : (BM:ℝ) ≤ C₀ := by dsimp only [C₀]; linarith only [hJ₀,BF.coe_nonneg]
  have hF₀ : (BF:ℝ) ≤ C₀ := by dsimp only [C₀]; linarith only [hJ₀,BM.coe_nonneg]
  have hRow := nativeTraining_parameterComparisonRow hρ h hReg N m hT w K₃ h₃ hK₃ L a
    Fbar hFe C₀ hC₀ (fun t x => (hMbar t x).trans hM₀)
    (fun t x => (hFbar t x).trans hF₀)
  have hAll := nativeFiniteTrainingGrid_errorComparison L hT.le hC₀ hε g v q u rq JA JC JH JB JD
    m.coeff.J RG RH hca hch hq hu hOps hTm hR hGEq hHEq hFTC hRow
  change ∀ t ∈ Icc 0 T,
    layerRMS L (q t)+gridMaximum L.val (nativeGridErrorNorm L g) t+
      gridMaximum L.val (nativeGridErrorNorm L v) t ≤
    (E*Btot)*(W+(1+P)/Real.sqrt (L.val:ℝ))
  intro t ht
  have h := hAll t ht
  refine h.trans ?_
  have hLinear : ε ≤ Btot*(W+(1+P)/Real.sqrt (L.val : ℝ)) := by
    simpa only [δ,div_eq_mul_inv] using hLinear'
  exact (mul_le_mul_of_nonneg_left hLinear hE.le).trans_eq (by ring)

end CompositionalNetwork.CLT

