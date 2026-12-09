module

public import CompositionalNetwork.CLT.PhysicalDataReadout
public import CompositionalNetwork.CLT.ActualAdjointParameter

/-! The integrated (D_z D_Θ\phi[g]\)-term in the genuine F readout. -/

public section
namespace CompositionalNetwork.CLT

open Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

noncomputable def stateParameterPartial (φ : Z → Θ → Z) (q : Z × Θ) :
    Z →L[ℝ] (Θ →L[ℝ] Z) :=
  fderiv ℝ (fun u => continuumParameterPartial φ u q.2) q.1

omit [CompleteSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [CompleteSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] in
theorem lipschitz_stateParameterPartial (φ : Z → Θ → Z) (K₃ : ℝ≥0)
    (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hB : JointThirdBound φ K₃) :
    ∃ B : ℝ≥0, LipschitzWith B (stateParameterPartial φ) := by
  obtain ⟨B, hB⟩ := lipschitz_restrictSecond φ K₃ h₃ hB
    (ContinuousLinearMap.inl ℝ Z Θ) (ContinuousLinearMap.inr ℝ Z Θ)
  refine ⟨B, ?_⟩
  have he : stateParameterPartial φ = fun x =>
    restrictSecond (ContinuousLinearMap.inl ℝ Z Θ) (ContinuousLinearMap.inr ℝ Z Θ)
      (jointSecond φ x) := by
    funext q
    exact stateParameterSecond_eq (h₃.of_le (by decide)) q.1 q.2
  rw [he]
  exact hB

omit [CompleteSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [CompleteSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] in
/-- Mixed Hessian symmetry makes the Assumption 2.2 bound for (D_ΘD_z)
also the bound used by (D_zD_Θ), without a fourth second-partial assumption. -/
theorem norm_stateParameterPartial_le_of_otherMixed (φ : Z → Θ → Z)
    (hc : ContDiff ℝ 2 (Function.uncurry φ)) (K : ℝ≥0)
    (hK : ∀ q, ‖parameterStatePartial φ q‖ ≤ (K : ℝ)) (q : Z × Θ) :
    ‖stateParameterPartial φ q‖ ≤ (K : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg K.coe_nonneg (norm_nonneg v))
  intro u
  change ‖fderiv ℝ (fun z => continuumParameterPartial φ z q.2) q.1 v u‖ ≤ _
  rw [continuum_mixedPartial_apply_eq hc]
  rw [← parameterStatePartial_eq_fderiv φ q]
  calc
    _ ≤ ‖parameterStatePartial φ q u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ((K : ℝ) * ‖u‖) * ‖v‖ := mul_le_mul_of_nonneg_right
      (((parameterStatePartial φ q).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (hK q) (norm_nonneg u))) (norm_nonneg v)
    _ = _ := by ring

set_option maxHeartbeats 1300000 in
theorem exists_actual_mixedParameterReadout
    {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (K K₃ : ℝ≥0) (hReg : ContinuumResidualRegularity φ K)
    (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (hMixed : ∀ q, ‖parameterStatePartial φ q‖ ≤ (K : ℝ))
    (G : ℝ → Depth → Θ → Θ) (Bg Cg : ℝ≥0)
    (hGS : ∀ (t : Icc (0 : ℝ) T) (r s : Depth) (a b : Θ),
      ‖G t r a - G t s b‖ ≤ (‖a - b‖ + |(r : ℝ) - s|) * (Cg : ℝ))
    (hGT : ∀ (t u : Icc (0 : ℝ) T) (s : Depth) (a : Θ),
      ‖G t s a - G u s a‖ ≤ (Bg : ℝ) * |(t : ℝ) - u|) :
    ∃ (FZ : Icc (0 : ℝ) T → Depth × Θ → Lp Z 2 (ρ.map Prod.fst) →L[ℝ] Θ) (B Ds Dt : ℝ≥0),
      (∀ (t : Icc (0 : ℝ) T) (s : Depth) (a : Θ) (g : Lp Z 2 (ρ.map Prod.fst)),
        FZ t (s, a) g = ∫ xy,
          (stateParameterPartial φ (z t s xy.1, G t s a) (g xy.1)).adjoint
            (p t s xy.1 xy.2) ∂ρ) ∧
      (∀ t q, ‖FZ t q‖ ≤ (B : ℝ)) ∧
      (∀ t, LipschitzWith Ds (FZ t)) ∧
      (∀ t u q, ‖FZ t q - FZ u q‖ ≤ (Dt : ℝ) * |(t : ℝ) - u|) := by
  obtain ⟨L, hL⟩ := lipschitz_stateParameterPartial φ K₃ h₃ hK₃
  obtain ⟨B, Ds, Dt, hR⟩ := actual_hessianParameterReadout_geometry hρ h K hReg
    (stateParameterPartial φ) L hL K (norm_stateParameterPartial_le_of_otherMixed φ hReg.smooth K hMixed)
    G Bg Cg hGS hGT
  let W : Lp Z 2 (ρ.map Prod.fst) →L[ℝ] Lp Z 2 ρ := terminalDataLift ρ
  obtain ⟨J, hJ, hB, hS, hT'⟩ := exists_parameterReadout_of_geometry ρ _ B Ds Dt hR W
  refine ⟨J, B * ‖W‖₊, Ds * ‖W‖₊, Dt * ‖W‖₊, ?_, ?_, hS, ?_⟩
  · intro t s a g
    rw [hJ]
    apply integral_congr_ae
    filter_upwards [terminalDataLift_ae_apply ρ g] with xy hx
    change transposeApplication (stateParameterPartial φ (z t s xy.1, G t s a)) (p t s xy.1 xy.2)
      (terminalDataLift ρ g xy) = _
    rw [hx, transposeApplication_apply]
  · intro t q
    rw [NNReal.coe_mul, coe_nnnorm]
    exact hB t q
  · intro t u q
    rw [NNReal.coe_mul, coe_nnnorm]
    exact hT' t u q

end CompositionalNetwork.CLT
