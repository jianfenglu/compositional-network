import CompositionalNetwork.ContinuumLawUnique
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import CompositionalNetwork.ContinuumWellPosedness
import CompositionalNetwork.LLN.AveragedDepth
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Exact depth-cell integrals for the original continuum state and adjoint.
These are the deterministic continuum terms in (210)–(211). -/
namespace CompositionalNetwork
open MeasureTheory Set Filter
open scoped NNReal Interval

/-- A globally defined representative of the forward averaged drift,
equal to the manuscript integrand throughout the physical interval. -/
noncomputable def fluctuationForwardDrift {X Z Θ : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [NormedAddCommGroup Θ] (φ : Z → Θ → Z)
    (μ : Measure (ParameterPath Θ)) (z : ℝ → X → Z) (r : ℝ) (x : X) : Z :=
  averagedResidual φ μ (projIcc 0 1 zero_le_one r) (z r x)

/-- The adjoint integrand appears with positive sign when traversing
a cell from its outgoing endpoint to its incoming endpoint. -/
noncomputable def fluctuationAdjointDrift {X Z Θ : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [CompleteSpace Z] [NormedAddCommGroup Θ]
    (φ : Z → Θ → Z) (μ : Measure (ParameterPath Θ))
    (z : ℝ → X → Z) (p : ℝ → X → Z → Z) (r : ℝ) (x : X) (y : Z) : Z :=
  (averagedStateJacobian φ μ (projIcc 0 1 zero_le_one r) (z r x)).adjoint (p r x y)

private theorem depth_integral_eq_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {q g : ℝ → E} (hg : ContinuousOn g unitInterval)
    (hd : ∀ r ∈ unitInterval, HasDerivWithinAt q (g r) unitInterval r)
    {a b : ℝ} (ha : a ∈ unitInterval) (hb : b ∈ unitInterval) (hab : a ≤ b) :
    ∫ r in a..b, g r = q b-q a := by
  have hs : Icc a b ⊆ unitInterval := fun _ hx => ⟨ha.1.trans hx.1,hx.2.trans hb.2⟩
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    ((HasDerivWithinAt.continuousOn hd).mono hs) ?_
    (ContinuousOn.intervalIntegrable_of_Icc hab (hg.mono hs))
  intro r hr
  have hi : r ∈ Ioo (0:ℝ) 1 := ⟨ha.1.trans_lt hr.1,hr.2.trans_le hb.2⟩
  exact ((hd r (Ioo_subset_Icc_self hi)).hasDerivAt (Icc_mem_nhds hi.1 hi.2)).hasDerivWithinAt

variable {X Z Θ : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] [MeasurableSpace Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
variable [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

/-- The exact solved continuum profiles admit their stated physical cell
integrals, for every data point. This uses no random finite-network premise. -/
theorem FiniteContinuumPathLawSolution.fluctuationCellIntegrals
    {T : ℝ} {ρ : Measure (X × Z)} {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (x : X) (y : Z)
    (L : ℕ+) (j : Fin L) :
    z t (llnDepthGrid L j.succ) x - z t (llnDepthGrid L j.castSucc) x =
      ∫ r in llnDepthGrid L j.castSucc..llnDepthGrid L j.succ,
        fluctuationForwardDrift φ (μ t) (z t) r x ∧
    p t (llnDepthGrid L j.castSucc) x y - p t (llnDepthGrid L j.succ) x y =
      ∫ r in llnDepthGrid L j.castSucc..llnDepthGrid L j.succ,
        fluctuationAdjointDrift φ (μ t) (z t) (p t) r x y := by
  letI : IsProbabilityMeasure (μ t) := h.isProbabilityMeasure ⟨t,ht⟩
  have hφ : ContDiff ℝ 1 (Function.uncurry φ) := hReg.smooth.of_le (by decide)
  have hz (r : ℝ) (hr : r ∈ unitInterval) :
      HasDerivWithinAt (fun s => z t s x) (fluctuationForwardDrift φ (μ t) (z t) r x)
        unitInterval r := by
    simpa only [fluctuationForwardDrift,projIcc_of_mem zero_le_one hr] using
      (h.forward t ht).2 ⟨r,hr⟩ x
  have hp (r : ℝ) (hr : r ∈ unitInterval) :
      HasDerivWithinAt (fun s => p t s x y) (-(fluctuationAdjointDrift φ (μ t) (z t) (p t) r x y))
        unitInterval r := by
    simpa only [fluctuationAdjointDrift,projIcc_of_mem zero_le_one hr] using
      (h.adjoint t ht).2 ⟨r,hr⟩ x y
  have hzC := continuousOn_iff_continuous_restrict.mp (HasDerivWithinAt.continuousOn hz)
  have hpC := continuousOn_iff_continuous_restrict.mp (HasDerivWithinAt.continuousOn hp)
  have hF : ContinuousOn (fun r => fluctuationForwardDrift φ (μ t) (z t) r x) unitInterval := by
    apply continuousOn_iff_continuous_restrict.mpr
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
    · exact Eventually.of_forall (fun γ => hφ.continuous.comp (hzC.prodMk γ.continuous))
  have hP : ContinuousOn (fun r => fluctuationAdjointDrift φ (μ t) (z t) (p t) r x y) unitInterval := by
    apply continuousOn_iff_continuous_restrict.mpr
    have he (s : Depth) : fluctuationAdjointDrift φ (μ t) (z t) (p t) s x y =
        (averagedStateJacobian φ (μ t) s (z t s x)).adjoint (p t s x y) := by
      rw [fluctuationAdjointDrift,projIcc_of_mem zero_le_one s.property]
    change Continuous (fun s : Depth => fluctuationAdjointDrift φ (μ t) (z t) (p t) s x y)
    simp_rw [he]
    have hJ := (continuous_averagedStateJacobian φ hφ (μ t) K hReg.state_bound).comp
      (continuous_id.prodMk hzC)
    exact (ContinuousLinearMap.adjoint.continuous.comp hJ).clm_apply hpC
  have ha := llnDepthGrid_mem_unitInterval L j.castSucc
  have hb := llnDepthGrid_mem_unitInterval L j.succ
  have hab := llnDepthGrid_castSucc_le_succ L j
  refine ⟨(depth_integral_eq_sub hF hz ha hb hab).symm,?_⟩
  have hEq := depth_integral_eq_sub hP.neg hp ha hb hab
  rw [intervalIntegral.integral_neg, neg_eq_iff_eq_neg, neg_sub] at hEq
  exact hEq.symm

end CompositionalNetwork
