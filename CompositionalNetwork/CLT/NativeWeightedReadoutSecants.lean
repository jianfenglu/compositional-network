import CompositionalNetwork.CLT.NativeWeightedForwardTime
import CompositionalNetwork.CLT.NativeWeightedAdjointTime
import CompositionalNetwork.CLT.NativeWeightedParameterTime

/-! Common physical time secant for every sampled C.10 readout. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter PhysicalResponseModel
open scoped ENNReal NNReal

private theorem norm_linear_readout_time_le
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (J J' : A →L[ℝ] B) (a b : A) :
    ‖J a-J' b‖ ≤ ‖J‖*‖a-b‖+‖J-J'‖*‖b‖ := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (J b) _).trans
  rw [← map_sub,← ContinuousLinearMap.sub_apply]
  exact add_le_add (J.le_opNorm (a-b)) ((J-J').le_opNorm b)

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

set_option maxSynthPendingDepth 3 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- All five real sampled operators have a common time bound in the
product state/canonical-response norm. The constants do not depend on
the sampled label, the two grid nodes, or the width. -/
theorem exists_nativeWeightedReadout_secants
    (hT : 0 ≤ T) (hρ : IsCompact ρ.support) {V : X →L[ℝ] Z} (K K₃ : ℝ≥0)
    (hReg : ContinuumResidualRegularity φ K) (hMom : InitialPathMoment μ₀)
    (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (hZZ : ∀ q, ‖stateStatePartial φ q‖ ≤ (K:ℝ))
    (hZΘ : ∀ q, ‖parameterStatePartial φ q‖ ≤ (K:ℝ))
    {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    (hsol : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (m : PhysicalResponseModel T ρ φ μ₀ μ z p) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (t u : Icc (0:ℝ) T) (s r : Depth) {B : ℝ}
      (A : m.NativeWeightedStateReadouts hT t s r B)
      (A' : m.NativeWeightedStateReadouts hT u s r B) (a : Θ) (w : PhysicalForcing T ρ),
      let S := (m.coeff.solve hT w).1
      let Q := m.responseRepresentative hT w
      let bound := D*(‖S t-S u‖+‖Q t-Q u‖+dist t u*(‖S u‖+‖Q u‖))
      ‖A.forwardA a w-A'.forwardA a w‖ ≤ bound ∧
      ‖m.weightedForwardParameterReadout hT t s a w-m.weightedForwardParameterReadout hT u s a w‖ ≤ bound ∧
      ‖A.adjointA a w-A'.adjointA a w‖ ≤ bound ∧
      ‖A.adjointB a w-A'.adjointB a w‖ ≤ bound ∧
      ‖m.weightedAdjointParameterReadout hT t s a w-m.weightedAdjointParameterReadout hT u s a w‖ ≤ bound := by
  obtain ⟨C,M,hC,hM,hDat⟩ := exists_nativeWeightedTrainingData hT hρ hReg hMom hsol m
  obtain ⟨DC,hDC,hDCB⟩ := exists_nativeWeightedAdjointB_time_sub_le K K₃ h₃ hK₃ hZZ m hT hC hM
  obtain ⟨DD,hDD,hDDD⟩ := nativeWeightedAdjointParameterMatrix_time_le K K₃ h₃ hK₃ hZΘ m hC hM
  obtain ⟨_,_,hGG,_⟩ := hsol.sampling_characteristic_moduli hT hρ hReg hMom
    m.G m.characteristic_zero m.characteristic_deriv
  let D := (K:ℝ)+(K:ℝ)*M+2*(K:ℝ)*C+DC+DD
  have hKM : 0 ≤ (K:ℝ)*M := by positivity
  have hKC : 0 ≤ 2*(K:ℝ)*C := by positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hk : (K:ℝ) ≤ D := by dsimp [D]; linarith only [hKM,hKC,hDC,hDD]
  have hkm : (K:ℝ)*M ≤ D := by dsimp [D]; linarith only [K.coe_nonneg,hKC,hDC,hDD]
  have hkc : 2*(K:ℝ)*C ≤ D := by dsimp [D]; linarith only [K.coe_nonneg,hKM,hDC,hDD]
  have hdc : DC ≤ D := by dsimp [D]; linarith only [K.coe_nonneg,hKM,hKC,hDD]
  have hdd : DD ≤ D := by dsimp [D]; linarith only [K.coe_nonneg,hKM,hKC,hDC]
  refine ⟨D,hD,?_⟩
  intro t u s r B A A' a w S Q bound
  obtain ⟨hG,hz,hp⟩ := hDat t u s
  have ht : dist t u = |(t:ℝ)-(u:ℝ)| := Real.dist_eq _ _
  have hP : ∀ᵐ xy ∂ρ, ‖p t s xy.1 xy.2-p u s xy.1 xy.2‖ ≤ C*dist t u ∧
      ‖p t s xy.1 xy.2‖ ≤ M := by rw [ht]; exact hp
  have hP' : ∀ᵐ xy ∂ρ, ‖p u s xy.1 xy.2‖ ≤ M := (hDat u u s).2.2.mono fun _ h => h.2
  have hZ : ∀ᵐ x ∂ρ.map Prod.fst, ‖z t s x-z u s x‖ ≤ C*dist t u := by rw [ht]; exact hz
  have hG' (b : Θ) : ‖m.G t s b-m.G u s b‖ ≤ C*dist t u := by rw [ht]; exact hG b
  have hPT : ∀ᵐ xy ∂ρ, ‖p t s xy.1 xy.2‖ ≤ M := hP.mono fun _ h => h.2
  have hPfull := hP.and hP'
  let Xδ := ‖S t-S u‖+‖Q t-Q u‖
  let X₀ := ‖S u‖+‖Q u‖
  have fold {c d v v' : ℝ} (hc : c ≤ D) (hd : d ≤ D) (hv : 0 ≤ v) (hv' : 0 ≤ v')
      (hV : v ≤ Xδ) (hV' : v' ≤ X₀) : c*v+d*dist t u*v' ≤ bound := by
    calc
      _ ≤ D*Xδ+(D*dist t u)*X₀ := add_le_add (mul_le_mul hc hV hv hD)
        (mul_le_mul (mul_le_mul_of_nonneg_right hd dist_nonneg) hV' hv' (by positivity))
      _ = _ := by dsimp only [bound,Xδ,X₀]; ring
  let g := (S t).1 s
  let g' := (S u).1 s
  let h := (S t).2 r
  let h' := (S u).2 r
  let q := Q t (s,a)
  let q' := Q u (s,a)
  have hg : ‖g-g'‖ ≤ Xδ :=
    ((ContinuousMap.norm_coe_le_norm ((S t).1-(S u).1) s).trans
      (norm_fst_le (S t-S u))).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hg' : ‖g'‖ ≤ X₀ :=
    ((ContinuousMap.norm_coe_le_norm (S u).1 s).trans (norm_fst_le (S u))).trans
      (le_add_of_nonneg_right (norm_nonneg _))
  have hh : ‖h-h'‖ ≤ Xδ :=
    ((ContinuousMap.norm_coe_le_norm ((S t).2-(S u).2) r).trans
      (norm_snd_le (S t-S u))).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hh' : ‖h'‖ ≤ X₀ :=
    ((ContinuousMap.norm_coe_le_norm (S u).2 r).trans (norm_snd_le (S u))).trans
      (le_add_of_nonneg_right (norm_nonneg _))
  have hq : ‖q-q'‖ ≤ Xδ :=
    (BoundedContinuousFunction.norm_coe_le_norm (Q t-Q u) (s,a)).trans
      (le_add_of_nonneg_left (norm_nonneg _))
  have hq' : ‖q'‖ ≤ X₀ :=
    (BoundedContinuousFunction.norm_coe_le_norm (Q u) (s,a)).trans
      (le_add_of_nonneg_left (norm_nonneg _))
  have hGA := nativeWeightedForwardA_time_sub_le hReg m hT t u s r A A' hC hC hz hG a w
  have hHA := nativeWeightedAdjointA_time_sub_le hReg m hT t u s r A A' hC hZ hG' a w
  have hHB := hDCB t u s r A A' a w hZ hG'
    (hPfull.mono fun _ h => ⟨h.1.1,h.1.2,h.2⟩)
  have hFM := (m.weightedForwardParameterMatrix_geometry hReg t s (hGG t t.property s).1).2 a
  have hDM := (m.weightedAdjointParameterMatrix_geometry K K₃ h₃ hK₃ hZΘ
    t s (hGG t t.property s).1 hM hPT).2 a
  have hFd := nativeWeightedForwardParameterMatrix_time_le hReg m t u s a hC hZ (hG' a)
  have hDd := hDDD t u s a hZ (hG' a) hP
  refine ⟨hGA.trans ?_,?_,hHA.trans ?_,hHB.trans ?_,?_⟩
  · simp only [weightedForwardResponseEval_apply,← ht]
    convert fold hk hkc (norm_nonneg _) (norm_nonneg _) hg hg' using 1; ring
  · simp only [weightedForwardParameterReadout,ContinuousLinearMap.comp_apply,weightedParameterResponseEval_apply]
    apply (norm_linear_readout_time_le _ _ q q').trans
    exact (add_le_add (mul_le_mul_of_nonneg_right hFM (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hFd (norm_nonneg _))).trans
      (fold hk hkc (norm_nonneg _) (norm_nonneg _) hq hq')
  · simp only [weightedAdjointResponseEval_apply]
    exact fold hk hkc (norm_nonneg _) (norm_nonneg _) hh hh'
  · simp only [weightedForwardResponseEval_apply]
    exact fold hkm hdc (norm_nonneg _) (norm_nonneg _) hg hg'
  · simp only [weightedAdjointParameterReadout,ContinuousLinearMap.comp_apply,weightedParameterResponseEval_apply]
    apply (norm_linear_readout_time_le _ _ q q').trans
    exact (add_le_add (mul_le_mul_of_nonneg_right hDM (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hDd (norm_nonneg _))).trans
      (fold hkm hdd (norm_nonneg _) (norm_nonneg _) hq hq')

end CompositionalNetwork.CLT
