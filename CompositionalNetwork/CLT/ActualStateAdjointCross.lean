module

public import CompositionalNetwork.CLT.ActualAveragedMatrixGeometry
public import CompositionalNetwork.CLT.SecondPartialCorrespondence
public import CompositionalNetwork.CLT.HilbertDepthKernel
public import CompositionalNetwork.CLT.DepthReadoutPrimitive
public import CompositionalNetwork.CLT.DataDuality
import CompositionalNetwork.CLT.AdjointAction

/-! Actual state-to-adjoint B coefficient in (43), (47b). -/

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

noncomputable def stateStatePartial (φ : Z → Θ → Z) (q : Z × Θ) :
    Z →L[ℝ] (Z →L[ℝ] Z) :=
  fderiv ℝ (fun u => continuumStatePartial φ u q.2) q.1

omit [CompleteSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [CompleteSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] in
theorem lipschitz_stateStatePartial (φ : Z → Θ → Z) (K₃ : ℝ≥0)
    (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hB : JointThirdBound φ K₃) :
    ∃ B : ℝ≥0, LipschitzWith B (stateStatePartial φ) := by
  obtain ⟨B, hB⟩ := lipschitz_restrictSecond φ K₃ h₃ hB
    (ContinuousLinearMap.inl ℝ Z Θ) (ContinuousLinearMap.inl ℝ Z Θ)
  refine ⟨B, ?_⟩
  have he : stateStatePartial φ = fun x =>
    restrictSecond (ContinuousLinearMap.inl ℝ Z Θ) (ContinuousLinearMap.inl ℝ Z Θ) (jointSecond φ x) := by
    funext q
    exact stateStateSecond_eq (h₃.of_le (by decide)) q.1 q.2
  rw [he]
  exact hB

set_option maxHeartbeats 1600000 in
theorem exists_actual_stateAdjointCrossCoefficient
    {T : ℝ} (hT : 0 ≤ T) {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀] (hMom : InitialPathMoment μ₀)
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (K K₃ : ℝ≥0) (hReg : ContinuumResidualRegularity φ K)
    (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (hSecond : ∀ q, ‖stateStatePartial φ q‖ ≤ (K : ℝ))
    (G : ℝ → Depth → Θ → Θ) (Bg Cg : ℝ≥0)
    (hGS : ∀ (t : Icc (0 : ℝ) T) (r s : Depth) (a b : Θ),
      ‖G t r a - G t s b‖ ≤ (‖a - b‖ + |(r : ℝ) - s|) * (Cg : ℝ))
    (hGT : ∀ (t u : Icc (0 : ℝ) T) (s : Depth) (a : Θ),
      ‖G t s a - G u s a‖ ≤ (Bg : ℝ) * |(t : ℝ) - u|)
    (hLaw : ∀ (t : Icc (0 : ℝ) T) (s : Depth),
      depthMarginal (μ t) s = Measure.map (G t s) (depthMarginal μ₀ s)) :
    ∃ (B : ResponsePath T (DepthResponse (Lp Z 2 (ρ.map Prod.fst))
          →L[ℝ] DepthResponse (Lp Z 2 ρ)))
      (J : ResponsePath T (DepthResponse (Lp Z 2 (ρ.map Prod.fst) →L[ℝ] Lp Z 2 ρ))),
      (∀ t s (g : Lp Z 2 (ρ.map Prod.fst)), J t s g =ᵐ[ρ] fun xy =>
        (depthAverageMatrix (stateStatePartial φ) (μ t) s (z t s xy.1) (g xy.1)).adjoint
          (p t s xy.1 xy.2)) ∧
      (∀ t (g : DepthResponse (Lp Z 2 (ρ.map Prod.fst))) (s : Depth),
        B t g s = ∫ r in (s : ℝ)..1,
          J t (continuumTimeClamp zero_le_one r) (g (continuumTimeClamp zero_le_one r))) := by
  obtain ⟨L, hL⟩ := lipschitz_stateStatePartial φ K₃ h₃ hK₃
  obtain ⟨hBn, hBc, Bs, Bt, hBs, hBt⟩ :=
    actual_averageMatrix_geometry hT hρ hMom h K hReg (stateStatePartial φ) L hL hSecond
      G Bg Cg hGS hGT hLaw
  obtain ⟨Dz, M, hDz, hM, hDepth⟩ := actual_profile_depth_difference hρ h K hReg
  obtain ⟨_, _, Tp, _, _, hTp, hTime⟩ := h.time_estimates hρ hReg
  let J₀ (t : Icc (0 : ℝ) T) (s : Depth) (xy : X × Z) :=
    depthAverageMatrix (stateStatePartial φ) (μ t) s (z t s xy.1)
  let R (t : Icc (0 : ℝ) T) (s : Depth) (xy : X × Z) :=
    adjointAction (J₀ t s xy) (p t s xy.1 xy.2)
  have hMeas (t : Icc (0 : ℝ) T) (s : Depth) : AEStronglyMeasurable (R t s) ρ := by
    letI : IsProbabilityMeasure (μ t) := h.isProbabilityMeasure t
    obtain ⟨_, hpB⟩ := finiteSolution_profile_bounds h K hReg t t.property
    have hp := continuumAdjoint_continuous_data (μ t) K hReg.state_lipschitz
      hReg.parameter_lipschitz hReg.zero hReg.statePartial_state_lipschitz
      hReg.statePartial_parameter_lipschitz hReg.state_bound
      (h.forward t t.property) (h.adjoint t t.property) hpB s
    exact (continuous_adjointAction.comp (((hBc t s).comp continuous_fst).prodMk hp)).aestronglyMeasurable
  have hKM : 0 ≤ (K : ℝ) * M := mul_nonneg K.coe_nonneg hM
  have hRn (t : Icc (0 : ℝ) T) (s : Depth) : ∀ᵐ xy ∂ρ, ‖R t s xy‖ ≤ (K : ℝ) * M := by
    filter_upwards [(hDepth t).1] with xy hxy
    exact (norm_adjointAction_le _ _).trans
      (mul_le_mul (hBn t s xy.1) (hxy s) (norm_nonneg _) K.coe_nonneg)
  let Ds : ℝ≥0 := ⟨(Bs : ℝ) * M + (K : ℝ) * Dz, by positivity⟩
  let Dt : ℝ≥0 := ⟨(Bt : ℝ) * M + (K : ℝ) * Tp, by positivity⟩
  have hRs (t : Icc (0 : ℝ) T) (r s : Depth) :
      ∀ᵐ xy ∂ρ, ‖R t r xy - R t s xy‖ ≤ (Ds : ℝ) * |(r : ℝ) - s| := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (hBs t r s),
      (hDepth t).2.2 r s, (hDepth t).1] with xy hjs hps hB
    refine (norm_adjointAction_sub_le _ _ _ _).trans ?_
    calc
      _ ≤ ((Bs : ℝ) * |(r : ℝ) - s|) * M + (K : ℝ) * (Dz * |(r : ℝ) - s|) :=
        add_le_add (mul_le_mul hjs (hB r) (norm_nonneg _) (by positivity))
          (mul_le_mul (hBn t s xy.1) hps (norm_nonneg _) K.coe_nonneg)
      _ = (Ds : ℝ) * |(r : ℝ) - s| := by dsimp [Ds]; ring
  have hRt (t u : Icc (0 : ℝ) T) (s : Depth) :
      ∀ᵐ xy ∂ρ, ‖R t s xy - R u s xy‖ ≤ (Dt : ℝ) * |(t : ℝ) - u| := by
    filter_upwards [ρ.support_mem_ae, (hDepth t).1] with xy hxy hB
    have hp := (hTime t t.property u u.property).2.2 s xy hxy
    refine (norm_adjointAction_sub_le _ _ _ _).trans ?_
    calc
      _ ≤ ((Bt : ℝ) * |(t : ℝ) - u|) * M + (K : ℝ) * (Tp * |(t : ℝ) - u|) :=
        add_le_add (mul_le_mul (hBt t u s xy.1) (hB s) (norm_nonneg _) (by positivity))
          (mul_le_mul (hBn u s xy.1) hp (norm_nonneg _) K.coe_nonneg)
      _ = (Dt : ℝ) * |(t : ℝ) - u| := by dsimp [Dt]; ring
  obtain ⟨B₀, hB₀, _, _⟩ := exists_hilbertDepthKernel ρ R hMeas hKM hRn Ds Dt hRs hRt
  let compJ : (Lp Z 2 ρ →L[ℝ] Lp Z 2 ρ) →L[ℝ] (Lp Z 2 (ρ.map Prod.fst) →L[ℝ] Lp Z 2 ρ) :=
    (ContinuousLinearMap.compL ℝ (Lp Z 2 (ρ.map Prod.fst)) (Lp Z 2 ρ) (Lp Z 2 ρ)).flip
      (terminalDataLift (E := Z) ρ)
  let CJ : DepthResponse (Lp Z 2 ρ →L[ℝ] Lp Z 2 ρ) →L[ℝ]
        DepthResponse (Lp Z 2 (ρ.map Prod.fst) →L[ℝ] Lp Z 2 ρ) :=
    pathOperator (X := ResponseDepth)
      (E := Lp Z 2 ρ →L[ℝ] Lp Z 2 ρ)
      (F := Lp Z 2 (ρ.map Prod.fst) →L[ℝ] Lp Z 2 ρ) (.const ResponseDepth compJ)
  let J : ResponsePath T (DepthResponse (Lp Z 2 (ρ.map Prod.fst) →L[ℝ] Lp Z 2 ρ)) :=
    ⟨fun t => CJ (B₀ t), CJ.continuous.comp B₀.continuous⟩
  let B : ResponsePath T (DepthResponse (Lp Z 2 (ρ.map Prod.fst)) →L[ℝ] DepthResponse (Lp Z 2 ρ)) :=
    ⟨fun t => suffixDepthReadout (J t), continuous_suffixDepthReadout J⟩
  refine ⟨B, J, ?_, ?_⟩
  · intro t s g
    change CJ (B₀ t) s g =ᵐ[ρ] _
    dsimp only [CJ]
    rw [pathOperator_apply, ContinuousMap.const_apply]
    change B₀ t s (terminalDataLift ρ g) =ᵐ[ρ] _
    filter_upwards [hB₀ t s (terminalDataLift ρ g), terminalDataLift_ae_apply ρ g] with xy hB hz
    rw [hB, hz]
    exact adjointAction_apply _ _ _
  · intro t g s
    exact suffixDepthReadout_apply (J t) g s

end CompositionalNetwork.CLT
