import CompositionalNetwork.CLT.ActualStateResponseDepth
import CompositionalNetwork.CLT.NativeSamplingResponseForcing
import CompositionalNetwork.CLT.PhysicalResponseCDGeometry
import CompositionalNetwork.CLT.PhysicalResponseStateGeometry

/-! Exact actual native state moduli (246), independently of the five
averaged Riemann rows. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory
open scoped ENNReal NNReal

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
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

set_option maxHeartbeats 1800000 in
include hρ h hReg in
theorem PhysicalResponseModel.nativeSamplingResponse_state_moduli
    (hMom : InitialPathMoment μ₀)
    (K₃ : ℝ≥0) (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (hZZ : ∀ q, ‖stateStatePartial φ q‖ ≤ (K : ℝ))
    (hZΘ : ∀ q, ‖parameterStatePartial φ q‖ ≤ (K : ℝ))
    (F : Icc (0 : ℝ) T → Depth → Θ → SamplingProfileSpace ρ)
    (hF : Continuous (fun x : (Icc (0 : ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    (B : ℝ) (hB : 0 ≤ B) (hFB : ∀ t s a, ‖F t s a‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ+) (a : Fin L → Θ) (t : Icc (0 : ℝ) T) (r s : Depth),
      |(s : ℝ)-(r : ℝ)| ≤ (L.val : ℝ)⁻¹ →
      let w := physicalForcingOfSamplingPath (initializedPhysicalSamplingPath hT L F hF a)
      let g := ((m.coeff.solve hT w).1 t).1
      let p := ((m.coeff.solve hT w).1 t).2
      (‖g s-g r‖ ≤ C / Real.sqrt (L.val : ℝ)) ∧
      (‖p s-p r‖ ≤ C / Real.sqrt (L.val : ℝ)) := by
  obtain ⟨_,hA,hAdj,_,_⟩ := m.exactStateAA_geometry hT hρ h K hReg hMom
  obtain ⟨BB,_,hBmat,_⟩ := m.exactStateB_geometry hT hρ h K hReg hMom K₃ h₃ hK₃ hZZ
  obtain ⟨BC,BD,_,_,hC,hD,hCL,hDL⟩ := m.exactParameterCD_geometry hT hρ h K hReg K₃ h₃ hK₃ hZΘ
  obtain ⟨B0,hB0,hState⟩ := m.response_uniform_bounds hT
  let S0 : ℝ := 1+((K : ℝ)+BC+BD+BB)*B0
  have hS0 : 0 ≤ S0 := by dsimp [S0]; positivity
  refine ⟨S0*B,mul_nonneg hS0 hB,?_⟩
  intro L a t r s hδ
  let w := physicalForcingOfSamplingPath (initializedPhysicalSamplingPath hT L F hF a)
  let N := Real.sqrt (L.val : ℝ)*B
  let R := B0*N
  let S := S0*N
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hR : 0 ≤ R := mul_nonneg hB0 hN
  have hS : 0 ≤ S := mul_nonneg hS0 hN
  obtain ⟨hW,hWG,hWH⟩ := physicalInitializedSamplingForcing_bounds hT L F hF B hB hFB a
  obtain ⟨hG,hH,hQ⟩ := hState w
  have hRN : B0*‖w‖ ≤ R := mul_le_mul_of_nonneg_left hW hB0
  have hh := m.state_depth_lipschitz hT w K.coe_nonneg BC.coe_nonneg BD.coe_nonneg BB.coe_nonneg
    hR hN hA hAdj hBmat hC hD (fun u => (hCL u).continuous) (fun u => (hDL u).continuous)
    (fun u q => (hG u q).trans hRN) (fun u q => (hH u q).trans hRN)
    (fun u q => (hQ u q).trans hRN) hWG hWH t r s
  have hSS : N+((K : ℝ)+BC+BD+BB)*R = S := by dsimp [S,R,S0]; ring
  simp only [hSS] at hh
  have hL : 0 < (L.val : ℝ) := Nat.cast_pos.mpr L.pos
  have hLsq : 0 < Real.sqrt (L.val : ℝ) := Real.sqrt_pos.mpr hL
  have he : S*(L.val : ℝ)⁻¹ = (S0*B)/Real.sqrt (L.val : ℝ) := by
    have he' : (L.val : ℝ) = (Real.sqrt (L.val : ℝ))^2 := (Real.sq_sqrt hL.le).symm
    dsimp [S,N]
    nth_rw 2 [he']
    field_simp
  have hbb := (mul_le_mul_of_nonneg_left hδ hS).trans_eq he
  exact ⟨hh.1.trans hbb,hh.2.trans hbb⟩

end CompositionalNetwork.CLT
