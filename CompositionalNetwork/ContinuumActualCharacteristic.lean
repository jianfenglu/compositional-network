module

public import CompositionalNetwork.ContinuumDepthQuantitative
public import CompositionalNetwork.ContinuumTimeEstimatesAssembly

@[expose] public section

/-! # The actual coordinate flow and depth marginals: (12), (16), (20) -/

namespace CompositionalNetwork
open Set MeasureTheory Filter
open scoped NNReal

variable {X Z Θ : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
variable [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
variable [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

set_option maxHeartbeats 1000000 in
/-- The coordinate flow of the actual finite-horizon nonlinear law
is jointly continuous, transports the correct marginal by (12), and
obeys the uniform depth/label and time estimates (16), (20). -/
theorem FiniteContinuumPathLawSolution.actual_coordinateCharacteristic
    {T : ℝ} (hT : 0 ≤ T)
    {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (K : ℝ≥0) (hReg : ContinuumResidualRegularity φ K) :
    ∃ (B C : ℝ) (G : ℝ → Depth → Θ → Θ), 0 ≤ B ∧ 0 ≤ C ∧
      (∀ s a, G 0 s a = a) ∧
      (∀ s a t, t ∈ Icc (0 : ℝ) T → HasDerivWithinAt (fun u => G u s a)
        (continuumCoordinateVelocity ρ φ (z t) (p t) s (G t s a)) (Icc 0 T) t) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ r s : Depth, ∀ a b,
        ‖G t r a - G t s b‖ ≤ (‖a - b‖ + |(r : ℝ) - (s : ℝ)|) * Real.exp (C * T)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ t' ∈ Icc (0 : ℝ) T, ∀ s a,
        ‖G t s a - G t' s a‖ ≤ B * |t - t'|) ∧
      Continuous (fun pt : Icc (0 : ℝ) T × Depth × Θ => G pt.1 pt.2.1 pt.2.2) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ s,
        depthMarginal (μ t) s = Measure.map (G t s) (depthMarginal μ₀ s)) := by
  obtain ⟨C, hC, hSpace⟩ := h.depthVelocity_Lipschitz hρ K hReg
  obtain ⟨M, hEnv⟩ := exists_fixedProfile_common_adjoint_envelope ρ hρ V K
  obtain ⟨_, Cq, Cp, _, hCq, hCp, hTime⟩ := h.time_estimates hρ hReg
  let v (t : ℝ) (s : Depth) (a : Θ) := continuumCoordinateVelocity ρ φ (z t) (p t) s a
  let B : ℝ := (K : ℝ) * M
  have hB : 0 ≤ B := mul_nonneg K.coe_nonneg M.coe_nonneg
  have hPt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      ∀ᵐ xy : X × Z ∂ρ, ∀ s : Depth, ‖p t s xy.1 xy.2‖ ≤ (M : ℝ) := by
    obtain ⟨hzB, hpB⟩ := finiteSolution_profile_bounds h K hReg t ht
    exact hEnv _ _ hzB hpB
  have hV (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (s : Depth) (a : Θ) : ‖v t s a‖ ≤ B :=
    norm_continuumCoordinateVelocity_le (ρ := ρ) φ (z t) (p t) K.coe_nonneg
      hReg.parameter_bound s a ((hPt t ht).mono (fun _ h => h s))
  have hBochner (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (s : Depth) (a : Θ) :
      Integrable (fun xy : X × Z => (continuumParameterPartial φ (z t s xy.1) a).adjoint
        (p t s xy.1 xy.2)) ρ := by
    letI : IsProbabilityMeasure (μ t) := h.isProbabilityMeasure ⟨t, ht⟩
    obtain ⟨_, hpB⟩ := finiteSolution_profile_bounds h K hReg t ht
    obtain ⟨hMeas, _, _, _⟩ := continuumVelocity_profile_controls (ρ := ρ) (μ t) φ K
      hReg.state_lipschitz hReg.parameter_lipschitz hReg.zero hReg.statePartial_state_lipschitz
      hReg.statePartial_parameter_lipschitz hReg.state_bound hReg.parameterPartial_continuous
      hReg.parameter_bound hReg.norm_parameterPartial_sub_le (h.forward t ht)
      (h.adjoint t ht) hpB (hPt t ht)
    apply Integrable.of_bound (hMeas s a) B
    filter_upwards [hPt t ht] with xy hxy
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul (hReg.parameter_bound _ _) (hxy s) (norm_nonneg _) K.coe_nonneg
  let Ct := (K : ℝ) * (Cp + Cq * M)
  have hCt : 0 ≤ Ct := by dsimp only [Ct]; positivity
  have hVT (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (t' : ℝ) (ht' : t' ∈ Icc (0 : ℝ) T)
      (s : Depth) (a : Θ) : ‖v t s a - v t' s a‖ ≤ Ct * |t - t'| := by
    let F (u : ℝ) (xy : X × Z) :=
      (continuumParameterPartial φ (z u s xy.1) a).adjoint (p u s xy.1 xy.2)
    have hPoint : ∀ᵐ xy : X × Z ∂ρ, ‖F t xy - F t' xy‖ ≤ Ct * |t - t'| := by
      filter_upwards [ρ.support_mem_ae, hPt t' ht'] with xy hxy hM
      let A := continuumParameterPartial φ (z t s xy.1) a
      let D := continuumParameterPartial φ (z t' s xy.1) a
      have hn : ‖A‖ ≤ (K : ℝ) := hReg.parameter_bound _ _
      have hq := (hTime t ht t' ht').2.1 s xy.1
      have hp := (hTime t ht t' ht').2.2 s xy hxy
      have hf : ‖A - D‖ ≤ (K : ℝ) * (Cq * |t - t'|) :=
        ((hReg.parameterPartial_state_lipschitz a).norm_sub_le _ _).trans
          (mul_le_mul_of_nonneg_left hq K.coe_nonneg)
      refine (norm_adjoint_apply_sub_le A D _ _).trans ?_
      calc
        _ ≤ (K : ℝ) * (Cp * |t - t'|) + ((K : ℝ) * (Cq * |t - t'|)) * M :=
          add_le_add (mul_le_mul hn hp (norm_nonneg _) K.coe_nonneg)
            (mul_le_mul hf (hM s) (norm_nonneg _) (by positivity))
        _ = _ := by unfold Ct; ring
    have H := norm_integral_le_of_norm_le_const (μ := ρ) hPoint
    rw [integral_sub (hBochner t ht s a) (hBochner t' ht' s a)] at H
    change ‖-(∫ xy, F t xy ∂ρ) - -(∫ xy, F t' xy ∂ρ)‖ ≤ _
    rw [show -(∫ xy, F t xy ∂ρ) - -(∫ xy, F t' xy ∂ρ) =
      -((∫ xy, F t xy ∂ρ) - (∫ xy, F t' xy ∂ρ)) by abel, norm_neg]
    simpa using H
  have hvtime (s : Depth) (a : Θ) : ContinuousOn (fun t => v t s a) (Icc (0 : ℝ) T) := by
    suffices H : LipschitzOnWith ⟨Ct,hCt⟩ (fun t => v t s a) (Icc (0 : ℝ) T) from H.continuousOn
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht t' ht'
    simpa only [dist_eq_norm, Real.norm_eq_abs] using hVT t ht t' ht' s a
  obtain ⟨G, hG0, hGD, hGS, hGT, hGC⟩ := exists_coordinateCharacteristic v hC hB hT hSpace hV hvtime
  have hSame (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (s : Depth) (γ : ParameterPath Θ) :
      Ψ t γ s = G t s (γ s) := by
    have hΨD (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) :
        HasDerivWithinAt (fun r => Ψ r γ s) (v u s (Ψ u γ s)) (Icc 0 T) u := by
      let ev : ParameterPath Θ →L[ℝ] Θ := ContinuousMap.evalCLM ℝ s
      exact ev.hasFDerivAt.comp_hasDerivWithinAt u (h.characteristic u hu γ)
    have H := norm_characteristic_sub_le hC hSpace s s hΨD (hGD s (γ s)) t ht
    simp only [h.init, hG0, sub_self, norm_zero, abs_zero, add_zero, zero_mul] at H
    exact sub_eq_zero.mp (norm_le_zero_iff.mp H)
  refine ⟨B, C, G, hB, hC, hG0, hGD, hGS, hGT, hGC, ?_⟩
  intro t ht s
  have hMeas : Measurable (G t s) := by
    let f : Θ → Icc (0 : ℝ) T × Depth × Θ := fun a => (⟨t,ht⟩, s, a)
    have hf : Continuous f := continuous_const.prodMk (continuous_const.prodMk continuous_id)
    have hg := hGC.comp hf
    simpa only [f, Function.comp_apply] using hg.measurable
  rw [h.law t ht, depthMarginal_map μ₀ (h.continuous_label ⟨t, ht⟩).measurable,
    depthMarginal, Measure.map_map hMeas (measurable_depthEval s)]
  exact congrArg (fun f => Measure.map f μ₀) (funext (hSame t ht s))

end CompositionalNetwork
