import CompositionalNetwork.CLT.ActualStateResponseDepth
import CompositionalNetwork.CLT.GenericResponseParameterModuli
import CompositionalNetwork.CLT.NativeResponseAveragedReadouts
import CompositionalNetwork.CLT.PhysicalResponseCDGeometry
import CompositionalNetwork.CLT.PhysicalResponseStateGeometry

/-! Native C.11 comparison fields, obtained from the actual response and
original initialization rather than an abstract Lipschitz input. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory
open scoped Interval ENNReal NNReal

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

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X]
  [BorelSpace Z] [SecondCountableTopology Z] [IsProbabilityMeasure ρ] in
/-- Actual averaged forward C row in (243), without the depth integration. -/
noncomputable def PhysicalResponseModel.instantParameterC
    (w : PhysicalResponseModel.PhysicalForcing T ρ) (t : Icc (0 : ℝ) T) (s : Depth) :
    ForwardDataHilbert ρ :=
  ∫ a, m.forward_parameter_matrix t (s,a) (m.responseRepresentative hT w t (s,a))
    ∂depthMarginal μ₀ s

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X]
  [BorelSpace Z] [SecondCountableTopology Z] [IsProbabilityMeasure ρ] in
/-- Actual averaged adjoint D row in (243), with the physical P_t(s)
already included in the Hilbert readout. -/
noncomputable def PhysicalResponseModel.instantParameterD
    (w : PhysicalResponseModel.PhysicalForcing T ρ) (t : Icc (0 : ℝ) T) (s : Depth) :
    AdjointDataHilbert ρ :=
  ∫ a, m.adjoint_parameter_matrix t (s,a) (m.responseRepresentative hT w t (s,a))
    ∂depthMarginal μ₀ s

omit [CompleteSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] in
private theorem norm_parameter_readout_pair
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Depth × Θ → Θ →L[ℝ] E} {L : ℝ≥0} (h : LipschitzWith L f)
    (r s : Depth) (a b : Θ) :
    ‖f (s,b)-f (r,a)‖ ≤ (L : ℝ)*(|(r : ℝ)-(s : ℝ)|+dist a b) := by
  have h' := h.dist_le_mul (s,b) (r,a)
  rw [dist_eq_norm (f (s,b)) (f (r,a))] at h'
  refine h'.trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
  change max (dist s r) (dist b a) ≤ _
  have hs : dist s r = |(s : ℝ)-(r : ℝ)| := Real.dist_eq (s : ℝ) (r : ℝ)
  rw [hs, abs_sub_comm (s : ℝ) (r : ℝ), dist_comm b a]
  exact max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left (abs_nonneg _))

theorem continuous_of_subtype_abs_lipschitz
    {E : Type*} [NormedAddCommGroup E] {f : Depth → E} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ r s : Depth, ‖f s-f r‖ ≤ L*|(s : ℝ)-(r : ℝ)|) : Continuous f := by
  apply (show LipschitzWith (⟨L,hL⟩ : ℝ≥0) f from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro r s
  rw [dist_eq_norm (f r) (f s)]
  exact h s r

private theorem nativeAction_depthModulus
    {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (A : Depth → U →L[ℝ] W) (v : Depth → U)
    (B D R S : ℝ) (hB : 0 ≤ B)
    (hA : ∀ s, ‖A s‖ ≤ B) (hAd : ∀ r s : Depth, ‖A r-A s‖ ≤ D*|(r : ℝ)-(s : ℝ)|)
    (hV : ∀ s, ‖v s‖ ≤ R) (hVd : ∀ r s : Depth, ‖v s-v r‖ ≤ S*|(s : ℝ)-(r : ℝ)|)
    (r s : Depth) : ‖A s (v s)-A r (v r)‖ ≤ (B*S+D*R)*|(s : ℝ)-(r : ℝ)| := by
  refine (norm_clmAction_sub_le (A s) (A r) (v s) (v r)).trans ?_
  calc
    _ ≤ B*(S*|(s : ℝ)-(r : ℝ)|)+(D*|(s : ℝ)-(r : ℝ)|)*R :=
      add_le_add (mul_le_mul (hA s) (hVd r s) (norm_nonneg _) hB)
        (mul_le_mul (hAd s r) (hV r) (norm_nonneg _) ((norm_nonneg _).trans (hAd s r)))
    _ = _ := by ring

set_option maxHeartbeats 1350000 in
set_option maxSynthPendingDepth 3 in
include hρ h hReg in
/-- Actual C.11 slopes for the deterministic comparison states and all five
averaged Hilbert integrands, uniformly in the deterministic forcing.
Includes the exact primitive equalities for both (C) and (D). -/
theorem PhysicalResponseModel.nativeDepthReadoutBounds
    (hMom : InitialPathMoment μ₀)
    (K₃ : ℝ≥0) (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (hZZ : ∀ q, ‖stateStatePartial φ q‖ ≤ (K : ℝ))
    (hZΘ : ∀ q, ‖parameterStatePartial φ q‖ ≤ (K : ℝ))
    (hΘΘ : ∀ q, ‖parameterParameterPartial φ q‖ ≤ (K : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : PhysicalResponseModel.PhysicalForcing T ρ) (N : ℝ),
      0 ≤ N → ‖w‖ ≤ N →
      (∀ t (r s : Depth), ‖(w t).1 s-(w t).1 r‖ ≤ N*|(s : ℝ)-(r : ℝ)|) →
      (∀ t (r s : Depth), ‖(w t).2 s-(w t).2 r‖ ≤ N*|(s : ℝ)-(r : ℝ)|) →
      let y := m.coeff.solve hT w
      let IsLip (g : Depth → ForwardDataHilbert ρ) :=
        ∀ r s : Depth, ‖g s-g r‖ ≤ C*N*|(s : ℝ)-(r : ℝ)|
      let JsLip (g : Depth → AdjointDataHilbert ρ) :=
        ∀ r s : Depth, ‖g s-g r‖ ≤ C*N*|(s : ℝ)-(r : ℝ)|
      ∀ t : Icc (0 : ℝ) T,
        IsLip (y.1 t).1 ∧ JsLip (y.1 t).2 ∧
        IsLip (fun s => m.coeff.A t s ((y.1 t).1 s)) ∧
        JsLip (fun s => m.coeff.Aadj t s ((y.1 t).2 s)) ∧
        JsLip (fun s => m.cross_matrix t s ((y.1 t).1 s)) ∧
        IsLip (m.instantParameterC hT w t) ∧ JsLip (m.instantParameterD hT w t) ∧
        (∀ s : Depth,
          m.coeff.C t (y.2 t) s =
            ∫ r in (0 : ℝ)..(s : ℝ), m.instantParameterC hT w t (continuumTimeClamp zero_le_one r)) ∧
        (∀ s : Depth,
          m.coeff.D t (y.2 t) s =
            ∫ r in (s : ℝ)..(1 : ℝ), m.instantParameterD hT w t (continuumTimeClamp zero_le_one r)) := by
  obtain ⟨DA,hA,hAdj,hAd,hAdjd⟩ := m.exactStateAA_geometry hT hρ h K hReg hMom
  obtain ⟨BB,DB,hB,hBd⟩ := m.exactStateB_geometry hT hρ h K hReg hMom K₃ h₃ hK₃ hZZ
  obtain ⟨BC,BD,LC,LD,hC,hD,hCL,hDL⟩ := m.exactParameterCD_geometry hT hρ h K hReg K₃ h₃ hK₃ hZΘ
  obtain ⟨BM,DM,BF,DF,F,hM,hML,hF,hFL,hFe⟩ :=
    m.exactParameterMF_geometry hT hρ h K hReg K₃ h₃ hK₃ hΘΘ hZΘ
  obtain ⟨C₀,hC₀,hMom₀⟩ := hMom.increments
  obtain ⟨B0,hB0,hSol⟩ := m.response_uniform_bounds hT
  let S0 : ℝ := 1+((K : ℝ)+BC+BD+BB)*B0
  let E : ℝ := Real.exp (((BM : ℝ)+1)*T)-1
  let Ls0 : ℝ := E*((BF : ℝ)*S0+((DM : ℝ)+(DF : ℝ))*B0)
  let La0 : ℝ := E*((DM : ℝ)+(DF : ℝ))*B0
  let Cc : ℝ := (BC : ℝ)*Ls0+B0*(LC : ℝ)+((BC : ℝ)*La0+B0*(LC : ℝ))*Real.sqrt C₀
  let Cd : ℝ := (BD : ℝ)*Ls0+B0*(LD : ℝ)+((BD : ℝ)*La0+B0*(LD : ℝ))*Real.sqrt C₀
  let Ca : ℝ := (K : ℝ)*S0+(DA : ℝ)*B0
  let Cb : ℝ := (BB : ℝ)*S0+(DB : ℝ)*B0
  have hS0 : 0 ≤ S0 := by dsimp [S0]; positivity
  have hE : 0 ≤ E := by
    dsimp [E]; exact sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hLs0 : 0 ≤ Ls0 := by dsimp [Ls0]; positivity
  have hLa0 : 0 ≤ La0 := by dsimp [La0]; positivity
  have hCc : 0 ≤ Cc := by dsimp [Cc]; positivity
  have hCd : 0 ≤ Cd := by dsimp [Cd]; positivity
  have hCa : 0 ≤ Ca := by dsimp [Ca]; positivity
  have hCb : 0 ≤ Cb := by dsimp [Cb]; positivity
  let Ctot := S0+Cc+Cd+Ca+Cb
  have hTot : 0 ≤ Ctot := by dsimp [Ctot]; positivity
  refine ⟨Ctot,hTot,?_⟩
  intro w N hN hW hWG hWH
  let y := m.coeff.solve hT w
  let q : ResponsePath T (BoundedContinuousFunction (Depth × Θ) Θ) :=
    m.point.profile hT y.1
  have hqeq : m.responseRepresentative hT w = q := rfl
  let R := B0*N
  let S := S0*N
  have hR : 0 ≤ R := by positivity
  have hS : 0 ≤ S := by positivity
  obtain ⟨hG₀,hH₀,hQ₀⟩ := hSol w
  have hNR : B0*‖w‖ ≤ R := mul_le_mul_of_nonneg_left hW hB0
  have hG (t : Icc (0 : ℝ) T) (s : Depth) : ‖(y.1 t).1 s‖ ≤ R := (hG₀ t s).trans hNR
  have hH (t : Icc (0 : ℝ) T) (s : Depth) : ‖(y.1 t).2 s‖ ≤ R := (hH₀ t s).trans hNR
  have hQphys (t : Icc (0 : ℝ) T) (a : Depth × Θ) :
      ‖m.responseRepresentative hT w t a‖ ≤ R := (hQ₀ t a).trans hNR
  have hQ (t : Icc (0 : ℝ) T) (a : Depth × Θ) : ‖q t a‖ ≤ R := by
    rw [← hqeq]
    exact hQphys t a
  have hSt := m.state_depth_lipschitz hT w K.coe_nonneg BC.coe_nonneg BD.coe_nonneg BB.coe_nonneg
    hR hN hA hAdj hB hC hD (fun t => (hCL t).continuous) (fun t => (hDL t).continuous)
    hG hH hQphys hWG hWH
  have hSS : N+((K : ℝ)+BC+BD+BB)*R = S := by dsimp [R,S,S0]; ring
  simp only [hSS] at hSt
  have hQd := PointwiseParameterCoefficients.profile_label_depthLipschitz (m := m.coeff)
    hT m.point y.1 BM DM BF DF F hM hML hF hFL hFe R S hR hS hG hH hQ
    (fun t r s => (hSt t r s).1) (fun t r s => (hSt t r s).2)
  have hQd' (t : Icc (0 : ℝ) T) (r s : Depth) (a b : Θ) :
      ‖q t (s,b)-q t (r,a)‖ ≤ (Ls0*N)*|(r : ℝ)-(s : ℝ)|+(La0*N)*dist a b := by
    refine (hQd t r s a b).trans_eq ?_
    rw [abs_sub_comm (s : ℝ) (r : ℝ)]
    dsimp [Ls0,La0,S,R,E]; ring
  have hPay {D : ℝ} (hD : D ≤ Ctot) (r s : Depth) :
      D*N*|(s : ℝ)-(r : ℝ)| ≤ Ctot*N*|(s : ℝ)-(r : ℝ)| :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD hN) (abs_nonneg _)
  have hGC (t : Icc (0 : ℝ) T) (r s : Depth) :
      ‖m.instantParameterC hT w t s-m.instantParameterC hT w t r‖ ≤ Cc*N*|(s : ℝ)-(r : ℝ)| := by
    unfold PhysicalResponseModel.instantParameterC
    rw [hqeq]
    have hMeas := ((hCL t).continuous.clm_apply (q t).continuous).stronglyMeasurable
    refine (samePathResponseReadout_depthDifference μ₀ (m.forward_parameter_matrix t) (q t)
      hMeas BC.coe_nonneg hR LC.coe_nonneg (mul_nonneg hLa0 hN) hC₀ (hC t) (hQ t)
      (fun r s a b => norm_parameter_readout_pair (hCL t) r s a b) (hQd' t) r s (hMom₀ r s)).trans_eq ?_
    rw [abs_sub_comm (s : ℝ) (r : ℝ)]
    dsimp [Cc,R]; ring
  have hGD (t : Icc (0 : ℝ) T) (r s : Depth) :
      ‖m.instantParameterD hT w t s-m.instantParameterD hT w t r‖ ≤ Cd*N*|(s : ℝ)-(r : ℝ)| := by
    unfold PhysicalResponseModel.instantParameterD
    rw [hqeq]
    have hMeas := ((hDL t).continuous.clm_apply (q t).continuous).stronglyMeasurable
    refine (samePathResponseReadout_depthDifference μ₀ (m.adjoint_parameter_matrix t) (q t)
      hMeas BD.coe_nonneg hR LD.coe_nonneg (mul_nonneg hLa0 hN) hC₀ (hD t) (hQ t)
      (fun r s a b => norm_parameter_readout_pair (hDL t) r s a b) (hQd' t) r s (hMom₀ r s)).trans_eq ?_
    rw [abs_sub_comm (s : ℝ) (r : ℝ)]
    dsimp [Cd,R]; ring
  have hBudget (B D : ℝ) : B*S+D*R = (B*S0+D*B0)*N := by dsimp [S,R]; ring
  dsimp only
  intro t
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro r s; exact (hSt t r s).1.trans (hPay (by dsimp [Ctot]; linarith) r s)
  · intro r s; exact (hSt t r s).2.trans (hPay (by dsimp [Ctot]; linarith) r s)
  · intro r s
    have H := nativeAction_depthModulus (m.coeff.A t) (y.1 t).1 _ _ R S K.coe_nonneg
      (hA t) (hAd t) (hG t) (fun r s => (hSt t r s).1) r s
    rw [hBudget] at H
    exact H.trans (hPay (D := Ca) (by dsimp [Ctot]; linarith) r s)
  · intro r s
    have H := nativeAction_depthModulus (m.coeff.Aadj t) (y.1 t).2 _ _ R S K.coe_nonneg
      (hAdj t) (hAdjd t) (hH t) (fun r s => (hSt t r s).2) r s
    rw [hBudget] at H
    exact H.trans (hPay (D := Ca) (by dsimp [Ctot]; linarith) r s)
  · intro r s
    have H := nativeAction_depthModulus (m.cross_matrix t) (y.1 t).1 _ _ R S BB.coe_nonneg
      (hB t) (hBd t) (hG t) (fun r s => (hSt t r s).1) r s
    rw [hBudget] at H
    exact H.trans (hPay (D := Cb) (by dsimp [Ctot]; linarith) r s)
  · intro r s; exact (hGC t r s).trans (hPay (by dsimp [Ctot]; linarith) r s)
  · intro r s; exact (hGD t r s).trans (hPay (by dsimp [Ctot]; linarith) r s)
  · intro s
    rw [m.forward_parameter_integral]
    unfold PhysicalResponseModel.instantParameterC
    rw [hqeq]
    exact averagedNativeParameterReadout_exactPrimitive μ₀ (m.forward_parameter_matrix t) (q t)
      BC R BC.coe_nonneg (hC t) (hQ t) (hCL t).continuous (q t).continuous
      (continuous_of_subtype_abs_lipschitz (mul_nonneg hCc hN) (hGC t)) (y.2 t)
      (by rw [← hqeq]; exact m.responseRepresentative_ae_class hT w t) 0 s s.property.1
  · intro s
    rw [m.adjoint_parameter_integral]
    unfold PhysicalResponseModel.instantParameterD
    rw [hqeq]
    exact averagedNativeParameterReadout_exactPrimitive μ₀ (m.adjoint_parameter_matrix t) (q t)
      BD R BD.coe_nonneg (hD t) (hQ t) (hDL t).continuous (q t).continuous
      (continuous_of_subtype_abs_lipschitz (mul_nonneg hCd hN) (hGD t)) (y.2 t)
      (by rw [← hqeq]; exact m.responseRepresentative_ae_class hT w t) s responseDepthOne s.property.2

end CompositionalNetwork.CLT
