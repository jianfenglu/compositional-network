module

public import CompositionalNetwork.CLT.LinearizationGeometry
public import CompositionalNetwork.CLT.ActualDepthSuffix
public import CompositionalNetwork.CLT.SecondPartialCorrespondence
import CompositionalNetwork.CLT.DataOperatorMeasurability
import CompositionalNetwork.CLT.AdjointAction

/-! Actual (44) mixed-derivative adjoint coefficient, using the same input
characteristic as the forward coefficient and the true data law. -/

public section

namespace CompositionalNetwork.CLT

open Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

/-- The mixed partial with the parameter argument first, exactly as in (D). -/
noncomputable def parameterStatePartial (φ : Z → Θ → Z) (q : Z × Θ) :
    Θ →L[ℝ] (Z →L[ℝ] Z) :=
  fderiv ℝ (continuumStatePartial φ q.1) q.2

omit [CompleteSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [CompleteSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] in
/-- Expose the formal derivative behind the named mixed parameter-state block. -/
theorem parameterStatePartial_eq_fderiv (φ : Z → Θ → Z) (q : Z × Θ) :
    parameterStatePartial φ q = fderiv ℝ (continuumStatePartial φ q.1) q.2 := by
  unfold parameterStatePartial
  rfl

omit [CompleteSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [CompleteSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] in
theorem lipschitz_parameterStatePartial (φ : Z → Θ → Z) (K₃ : ℝ≥0)
    (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hB : JointThirdBound φ K₃) :
    ∃ B : ℝ≥0, LipschitzWith B (parameterStatePartial φ) := by
  obtain ⟨B, hB⟩ := lipschitz_restrictSecond φ K₃ h₃ hB
    (ContinuousLinearMap.inr ℝ Z Θ) (ContinuousLinearMap.inl ℝ Z Θ)
  refine ⟨B, ?_⟩
  have he : parameterStatePartial φ = fun x =>
    restrictSecond (ContinuousLinearMap.inr ℝ Z Θ) (ContinuousLinearMap.inl ℝ Z Θ)
      (jointSecond φ x) := by
    funext q
    exact parameterStateSecond_eq (h₃.of_le (by decide)) q.1 q.2
  rw [he]
  exact hB

set_option maxHeartbeats 1200000 in
/-- Literal physical adjoint parameter coefficient, with suffix integration
and uniform time regularity on all of (H_Θ), not just bounded profiles.
The norm bounds on the characteristic supplied here are (16), (20). -/
theorem exists_actual_adjointParameterCoefficient
    {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (K K₃ : ℝ≥0) (hReg : ContinuumResidualRegularity φ K)
    (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (hMixed : ∀ v, ‖parameterStatePartial φ v‖ ≤ (K : ℝ))
    (G : ℝ → Depth → Θ → Θ) (Bg Cg : ℝ≥0)
    (hGS : ∀ (t : Icc (0 : ℝ) T) (r s : Depth) (a b : Θ),
      ‖G t r a - G t s b‖ ≤ (‖a - b‖ + |(r : ℝ) - s|) * (Cg : ℝ))
    (hGT : ∀ (t u : Icc (0 : ℝ) T) (s : Depth) (a : Θ),
      ‖G t s a - G u s a‖ ≤ (Bg : ℝ) * |(t : ℝ) - u|) :
    ∃ (B : ℝ≥0)
      (D : ResponsePath T (InitialParameterHilbert μ₀ →L[ℝ] DepthResponse (Lp Z 2 ρ)))
      (J : Icc (0 : ℝ) T → Depth × Θ → Θ →L[ℝ] Lp Z 2 ρ),
      (∀ t s a v, J t (s,a) v =ᵐ[ρ] fun xy =>
        (parameterStatePartial φ (z t s xy.1, G t s a) v).adjoint (p t s xy.1 xy.2)) ∧
      (∀ t, Continuous (J t)) ∧ LipschitzWith B D ∧
      (∀ (t : Icc (0 : ℝ) T) (u : InitialParameterHilbert μ₀) (s : Depth),
        D t u s = ∫ x in (fun q : Depth × Θ => (q.1 : ℝ)) ⁻¹' Ioc (s : ℝ) 1,
          J t x (u x) ∂initialDepthLabelLaw μ₀) := by
  obtain ⟨Kd, hKd⟩ := lipschitz_parameterStatePartial φ K₃ h₃ hK₃
  obtain ⟨Dz, M, hDz, hM, hDepth⟩ := actual_profile_depth_difference hρ h K hReg
  obtain ⟨_, Tz, Tp, _, hTz, hTp, hTime⟩ := h.time_estimates hρ hReg
  let J₂ (t : Icc (0 : ℝ) T) (q : Depth × Θ) (xy : X × Z) :=
    parameterStatePartial φ (z t q.1 xy.1, G t q.1 q.2)
  let J₀ (t : Icc (0 : ℝ) T) (q : Depth × Θ) (xy : X × Z) :=
    adjointAction (J₂ t q xy) (p t q.1 xy.1 xy.2)
  have hJ₀ (t : Icc (0 : ℝ) T) (q : Depth × Θ) : AEStronglyMeasurable (J₀ t q) ρ := by
    letI : IsProbabilityMeasure (μ t) := h.isProbabilityMeasure t
    obtain ⟨_, hpB⟩ := finiteSolution_profile_bounds h K hReg t t.property
    have hz := continuumForward_continuous_data (μ t) K hReg.state_lipschitz
      hReg.parameter_lipschitz hReg.zero (h.forward t t.property) q.1
    have hp := continuumAdjoint_continuous_data (μ t) K hReg.state_lipschitz
      hReg.parameter_lipschitz hReg.zero hReg.statePartial_state_lipschitz
      hReg.statePartial_parameter_lipschitz hReg.state_bound
      (h.forward t t.property) (h.adjoint t t.property) hpB q.1
    have hJ : Continuous (J₂ t q) :=
      hKd.continuous.comp ((hz.comp continuous_fst).prodMk continuous_const)
    exact (continuous_adjointAction.comp (hJ.prodMk hp)).aestronglyMeasurable
  have hz₀ (t : Icc (0 : ℝ) T) (q : Depth × Θ) : ∀ᵐ xy ∂ρ, ‖J₀ t q xy‖ ≤ (K : ℝ) * M := by
    filter_upwards [(hDepth t).1] with xy hxy
    exact (norm_adjointAction_le _ _).trans
      (mul_le_mul (hMixed _) (hxy q.1) (norm_nonneg _) K.coe_nonneg)
  have hKM : 0 ≤ (K : ℝ) * M := mul_nonneg K.coe_nonneg hM
  let J (t : Icc (0 : ℝ) T) (q : Depth × Θ) : Θ →L[ℝ] Lp Z 2 ρ :=
    dataKernelL2 ρ (J₀ t q) (hJ₀ t q) hKM (hz₀ t q)
  have hBound (t : Icc (0 : ℝ) T) (q : Depth × Θ) : ‖J t q‖ ≤ (K : ℝ) * M :=
    norm_dataKernelL2_le ρ _ _ _ _
  let Bs : ℝ≥0 := ⟨((Kd : ℝ) * (Dz + 2 * Cg)) * M + (K : ℝ) * Dz, by positivity⟩
  have hJC (t : Icc (0 : ℝ) T) : Continuous (J t) := by
    apply (show LipschitzWith Bs (J t) from ?_).continuous
    apply LipschitzWith.of_dist_le_mul (f := J t)
    intro q r
    rw [dist_eq_norm (J t q)]
    apply norm_dataKernelL2_sub_le ρ _ _ _ _ hKM (by positivity) _ _
    have hZ := ae_of_ae_map measurable_fst.aemeasurable ((hDepth t).2.1 q.1 r.1)
    filter_upwards [hZ, (hDepth t).2.2 q.1 r.1, (hDepth t).1] with xy hz hp hB
    have h₁ : |(q.1 : ℝ) - r.1| ≤ dist q r := le_max_left (dist q.1 r.1) (dist q.2 r.2)
    have h₂ : ‖q.2 - r.2‖ ≤ dist q r := by rw [← dist_eq_norm q.2]; exact le_max_right _ _
    have hG : ‖G t q.1 q.2 - G t r.1 r.2‖ ≤ (2 * (Cg : ℝ)) * dist q r := by
      refine (hGS t q.1 r.1 q.2 r.2).trans ?_
      calc
        _ ≤ (dist q r + dist q r) * (Cg : ℝ) :=
          mul_le_mul_of_nonneg_right (add_le_add h₂ h₁) Cg.coe_nonneg
        _ = _ := by ring
    have hH₀ : ‖J₂ t q xy - J₂ t r xy‖ ≤ (Kd : ℝ) * ((Dz + 2 * Cg) * dist q r) := by
      let x := (z t q.1 xy.1, G t q.1 q.2)
      let y := (z t r.1 xy.1, G t r.1 r.2)
      have hh := hKd.dist_le_mul x y
      rw [dist_eq_norm (parameterStatePartial φ x), dist_eq_norm x] at hh
      apply hh.trans
      apply mul_le_mul_of_nonneg_left _ Kd.coe_nonneg
      rw [Prod.norm_def]
      apply max_le
      · exact (hz.trans (mul_le_mul_of_nonneg_left h₁ hDz)).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) dist_nonneg)
      · exact hG.trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hDz) dist_nonneg)
    refine (norm_adjointAction_sub_le _ _ _ _).trans ?_
    calc
      _ ≤ ((Kd : ℝ) * ((Dz + 2 * Cg) * dist q r)) * M + (K : ℝ) * (Dz * dist q r) :=
        add_le_add (mul_le_mul hH₀ (hB q.1) (norm_nonneg _) (by positivity))
          (mul_le_mul (hMixed _) (hp.trans (mul_le_mul_of_nonneg_left h₁ hDz))
            (norm_nonneg _) K.coe_nonneg)
      _ = (Bs : ℝ) * dist q r := by dsimp [Bs]; ring
  let hJ (t : Icc (0 : ℝ) T) : AEStronglyMeasurable (J t) (initialDepthLabelLaw μ₀) :=
    continuous_l2DataOperator_aestronglyMeasurable (ρ := ρ) (hJC t)
  let Bt : ℝ≥0 := ⟨((Kd : ℝ) * (Tz + Bg)) * M + (K : ℝ) * Tp, by positivity⟩
  have hJtime (t u : Icc (0 : ℝ) T) (q : Depth × Θ) :
      ‖J t q - J u q‖ ≤ (Bt : ℝ) * |(t : ℝ) - u| := by
    apply norm_dataKernelL2_sub_le ρ _ _ _ _ hKM (by positivity) _ _
    filter_upwards [ρ.support_mem_ae, (hDepth t).1] with xy hs hB
    have hz := (hTime t t.property u u.property).2.1 q.1 xy.1
    have hp := (hTime t t.property u u.property).2.2 q.1 xy hs
    have hG := hGT t u q.1 q.2
    have hH₀ : ‖J₂ t q xy - J₂ u q xy‖ ≤ (Kd : ℝ) * ((Tz + Bg) * |(t : ℝ) - u|) := by
      let x := (z t q.1 xy.1, G t q.1 q.2)
      let y := (z u q.1 xy.1, G u q.1 q.2)
      have hh := hKd.dist_le_mul x y
      rw [dist_eq_norm (parameterStatePartial φ x), dist_eq_norm x] at hh
      apply hh.trans
      apply mul_le_mul_of_nonneg_left _ Kd.coe_nonneg
      rw [Prod.norm_def]
      apply max_le
      · exact hz.trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right Bg.coe_nonneg) (abs_nonneg _))
      · exact hG.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hTz) (abs_nonneg _))
    refine (norm_adjointAction_sub_le _ _ _ _).trans ?_
    calc
      _ ≤ ((Kd : ℝ) * ((Tz + Bg) * |(t : ℝ) - u|)) * M + (K : ℝ) * (Tp * |(t : ℝ) - u|) :=
        add_le_add (mul_le_mul hH₀ (hB q.1) (norm_nonneg _) (by positivity))
          (mul_le_mul (hMixed _) hp (norm_nonneg _) K.coe_nonneg)
      _ = (Bt : ℝ) * |(t : ℝ) - u| := by dsimp [Bt]; ring
  let hB (t : Icc (0 : ℝ) T) : ∀ᵐ q ∂initialDepthLabelLaw μ₀, ‖J t q‖ ≤ (K : ℝ) * M :=
    Eventually.of_forall (hBound t)
  let D₀ t := initialSuffixKernel μ₀ (J t) (hJ t) hKM (hB t)
  have hDL : LipschitzWith (2 * Bt) D₀ := by
    apply LipschitzWith.of_dist_le_mul (f := D₀)
    intro t u
    rw [dist_eq_norm (D₀ t)]
    change _ ≤ ((2 * Bt : ℝ≥0) : ℝ) * dist (t : ℝ) (u : ℝ)
    rw [Real.dist_eq, NNReal.coe_mul, NNReal.coe_ofNat, mul_assoc]
    exact norm_initialSuffixKernel_sub_le μ₀ (J t) (J u) (hJ t) (hJ u) hKM hKM
      (mul_nonneg Bt.coe_nonneg (abs_nonneg _)) (hB t) (hB u) (Eventually.of_forall (hJtime t u))
  refine ⟨2 * Bt, ⟨D₀, hDL.continuous⟩, J, ?_, hJC, hDL, ?_⟩
  · intro t s a v
    have hh := dataKernelL2_ae_apply ρ (J₀ t (s,a)) (hJ₀ t (s,a)) hKM (hz₀ t (s,a)) v
    simpa only [J, J₀, adjointAction_apply, J₂] using hh
  · intro t u s
    exact initialSuffixKernel_apply μ₀ _ _ _ _ _ _

end CompositionalNetwork.CLT
