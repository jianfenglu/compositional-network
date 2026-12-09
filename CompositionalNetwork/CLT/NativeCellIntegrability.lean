import CompositionalNetwork.CLT.NativeFluctuationCells

/-! Expose the two original depth-drift continuity premises of the
C.7 cell-integral proof without changing that frozen source or its
two endpoint identities. -/

namespace CompositionalNetwork.CLT

open Set MeasureTheory Filter
open scoped NNReal Interval

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

set_option maxHeartbeats 1400000 in
/-- The very same forward and adjoint depth drifts as the actual finite
fluctuation cell equations. No moment of the initial labels is needed
to infer local integrability. -/
theorem actualFluctuationDrifts_continuousOn
    {T : ℝ} {ρ : Measure (X × Z)} {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (x : X) (y : Z) :
    ContinuousOn (fun r => fluctuationForwardDrift φ (μ t) (z t) r x) unitInterval ∧
    ContinuousOn (fun r => fluctuationAdjointDrift φ (μ t) (z t) (p t) r x y) unitInterval := by
  letI : IsProbabilityMeasure (μ t) := h.isProbabilityMeasure ⟨t,ht⟩
  have hφ : ContDiff ℝ 1 (Function.uncurry φ) := hReg.smooth.of_le (by decide)
  have hzD (r : ℝ) (hr : r ∈ unitInterval) :
      HasDerivWithinAt (fun s => z t s x) (fluctuationForwardDrift φ (μ t) (z t) r x)
        unitInterval r := by
    simpa only [fluctuationForwardDrift,projIcc_of_mem zero_le_one hr] using
      (h.forward t ht).2 ⟨r,hr⟩ x
  have hpD (r : ℝ) (hr : r ∈ unitInterval) :
      HasDerivWithinAt (fun s => p t s x y) (-(fluctuationAdjointDrift φ (μ t) (z t) (p t) r x y))
        unitInterval r := by
    simpa only [fluctuationAdjointDrift,projIcc_of_mem zero_le_one hr] using
      (h.adjoint t ht).2 ⟨r,hr⟩ x y
  have hz := continuousOn_iff_continuous_restrict.mp (HasDerivWithinAt.continuousOn hzD)
  have hp := continuousOn_iff_continuous_restrict.mp (HasDerivWithinAt.continuousOn hpD)
  constructor
  · apply continuousOn_iff_continuous_restrict.mpr
    have he (s : Depth) : fluctuationForwardDrift φ (μ t) (z t) s x =
        ∫ γ : ParameterPath Θ, φ (z t s x) (γ s) ∂μ t := by
      rw [fluctuationForwardDrift,projIcc_of_mem zero_le_one s.property,averagedResidual]
    change Continuous (fun s : Depth => fluctuationForwardDrift φ (μ t) (z t) s x)
    simp_rw [he]
    let M := (K:ℝ)*‖V x‖*Real.exp K
    apply continuous_of_dominated (bound := fun _ => M)
    · intro s
      exact (hφ.continuous.comp (continuous_const.prodMk (continuous_eval_const s))).aestronglyMeasurable
    · intro s
      refine Eventually.of_forall fun γ => ?_
      have hzB := (finiteSolution_profile_bounds h K hReg t ht).1 s x
      have hB : ‖φ (z t s x) (γ s)‖ ≤ (K:ℝ)*‖z t s x‖ := by
        simpa only [hReg.zero (γ s),sub_zero] using
          (hReg.state_lipschitz (γ s)).norm_sub_le (z t s x) 0
      have hK : Real.exp ((K:ℝ)*(s:ℝ)) ≤ Real.exp K :=
        Real.exp_le_exp.mpr (mul_le_of_le_one_right K.coe_nonneg s.property.2)
      calc
        _ ≤ (K:ℝ)*(‖V x‖*Real.exp K) :=
          hB.trans (mul_le_mul_of_nonneg_left
            (hzB.trans (mul_le_mul_of_nonneg_left hK (norm_nonneg _))) K.coe_nonneg)
        _ = M := by dsimp [M]; ring
    · exact integrable_const M
    · exact Eventually.of_forall (fun γ => hφ.continuous.comp (hz.prodMk γ.continuous))
  · apply continuousOn_iff_continuous_restrict.mpr
    have he (s : Depth) : fluctuationAdjointDrift φ (μ t) (z t) (p t) s x y =
        (averagedStateJacobian φ (μ t) s (z t s x)).adjoint (p t s x y) := by
      rw [fluctuationAdjointDrift,projIcc_of_mem zero_le_one s.property]
    change Continuous (fun s : Depth => fluctuationAdjointDrift φ (μ t) (z t) (p t) s x y)
    simp_rw [he]
    have hJ := (continuous_averagedStateJacobian φ hφ (μ t) K hReg.state_bound).comp
      (continuous_id.prodMk hz)
    exact (ContinuousLinearMap.adjoint.continuous.comp hJ).clm_apply hp

/-- Genuine integrability on each original unrounded finite-layer depth cell. -/
theorem actualFluctuationCellIntegrable
    {T : ℝ} {ρ : Measure (X × Z)} {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (x : X) (y : Z) (L : ℕ+) (j : Fin L) :
    IntervalIntegrable (fun r => fluctuationForwardDrift φ (μ t) (z t) r x) volume
      (llnDepthGrid L j.castSucc) (llnDepthGrid L j.succ) ∧
    IntervalIntegrable (fun r => fluctuationAdjointDrift φ (μ t) (z t) (p t) r x y) volume
      (llnDepthGrid L j.castSucc) (llnDepthGrid L j.succ) := by
  obtain ⟨hF,hP⟩ := actualFluctuationDrifts_continuousOn hReg h t ht x y
  have ha := llnDepthGrid_mem_unitInterval L j.castSucc
  have hb := llnDepthGrid_mem_unitInterval L j.succ
  have hab := llnDepthGrid_castSucc_le_succ L j
  have hs : Icc (llnDepthGrid L j.castSucc) (llnDepthGrid L j.succ) ⊆ unitInterval :=
    fun _ hx => ⟨ha.1.trans hx.1,hx.2.trans hb.2⟩
  exact ⟨ContinuousOn.intervalIntegrable_of_Icc hab (hF.mono hs),
    ContinuousOn.intervalIntegrable_of_Icc hab (hP.mono hs)⟩

end CompositionalNetwork.CLT
