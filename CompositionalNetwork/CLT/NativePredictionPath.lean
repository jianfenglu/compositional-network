import CompositionalNetwork.CLT.NativeTrainingForwardClass
import CompositionalNetwork.ContinuumTimeEstimatesAssembly

/-! Continuity of the exact original sampled forward Hilbert fluctuations.
This uses the compact-data representative already constructed for C.12. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] [ProperSpace Θ]

omit [CompleteSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [CompleteSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
  [ProperSpace Θ] in
/-- A fixed-width uniform layer estimate, with no dependence on the input
point or sampled parameters. Its constant is never used for a width rate. -/
theorem finite_forwardState_fixedWidth_lipschitz
    (L : ℕ+) {φ : Z → Θ → Z} {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    (i : Fin (L.val+1)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ θ₁ θ₂ : Fin L → Θ, ∀ x : Z,
      ‖forwardState L φ θ₁ x i-forwardState L φ θ₂ x i‖ ≤ B * ‖θ₁-θ₂‖ := by
  have hH : 0 ≤ (L.val:ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  induction i using Fin.induction with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    intro θ₁ θ₂ x
    simp
  | succ j ih =>
    obtain ⟨B,hB,hIH⟩ := ih
    let δ : ℝ := (L.val:ℝ)⁻¹
    refine ⟨B + δ * ((K : ℝ) * B + K), by positivity, ?_⟩
    intro θ₁ θ₂ x
    let u := forwardState L φ θ₁ x j.castSucc
    let v := forwardState L φ θ₂ x j.castSucc
    rw [forwardState_succ,forwardState_succ]
    change ‖(u+δ•φ u (θ₁ j))-(v+δ•φ v (θ₂ j))‖ ≤ _
    rw [add_sub_add_comm, ←smul_sub]
    have hu : ‖u-v‖ ≤ B * ‖θ₁-θ₂‖ := hIH θ₁ θ₂ x
    have ha : ‖θ₁ j - θ₂ j‖ ≤ ‖θ₁-θ₂‖ := norm_le_pi_norm (θ₁-θ₂) j
    have hz : ‖φ u (θ₁ j) - φ v (θ₁ j)‖ ≤ (K:ℝ) * ‖u-v‖ := by
      simpa only [dist_eq_norm] using (hReg.state_lipschitz (θ₁ j)).dist_le_mul u v
    have hθ : ‖φ v (θ₁ j) - φ v (θ₂ j)‖ ≤ (K:ℝ) * ‖θ₁ j-θ₂ j‖ := by
      simpa only [dist_eq_norm] using (hReg.parameter_lipschitz v).dist_le_mul (θ₁ j) (θ₂ j)
    have htri : ‖φ u (θ₁ j)-φ v (θ₂ j)‖ ≤
        ‖φ u (θ₁ j)-φ v (θ₁ j)‖ + ‖φ v (θ₁ j)-φ v (θ₂ j)‖ := by
      simpa only [dist_eq_norm] using (dist_triangle (φ u (θ₁ j)) (φ v (θ₁ j)) (φ v (θ₂ j)))
    have hφ : ‖φ u (θ₁ j)-φ v (θ₂ j)‖ ≤ (K:ℝ)*‖u-v‖ + (K:ℝ)*‖θ₁ j-θ₂ j‖ :=
      htri.trans (add_le_add hz hθ)
    calc
      _ ≤ ‖u-v‖ + δ * ‖φ u (θ₁ j)-φ v (θ₂ j)‖ := by
        simpa only [norm_smul, Real.norm_of_nonneg (show 0 ≤ δ from hH)] using
          norm_add_le (u-v) (δ • (φ u (θ₁ j)-φ v (θ₂ j)))
      _ ≤ B * ‖θ₁-θ₂‖ + δ * ((K:ℝ)*(B*‖θ₁-θ₂‖) + (K:ℝ)*‖θ₁-θ₂‖) := by
        exact add_le_add hu (mul_le_mul_of_nonneg_left (hφ.trans
          (add_le_add (mul_le_mul_of_nonneg_left hu K.coe_nonneg)
            (mul_le_mul_of_nonneg_left ha K.coe_nonneg))) hH)
      _ = _ := by ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The actual (48) Hilbert class is jointly continuous in training time and
the native independent layer labels, at every fixed width and layer. -/
theorem nativeTrainingForwardClass_joint_continuous
    {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z} {hφ : ContDiff ℝ 1 (Function.uncurry φ)}
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    (N : NativeFluctuationFamily T ρ hρ V φ hφ z p)
    (L : ℕ+) (i : Fin (L.val+1)) :
    Continuous (fun ta : Icc (0:ℝ) T × (Fin L → Θ) =>
      nativeTrainingForwardClass hρ h hReg N ta.1 L ta.2 i) := by
  let A := Icc (0:ℝ) T × (Fin L → Θ)
  let P : A → ForwardDataHilbert ρ := fun ta => nativeTrainingForwardClass hρ h hReg N ta.1 L ta.2 i
  let F : A → (Fin L → Θ) := fun ta => N.trained L ta.1 ta.2
  let s : Depth := ⟨llnDepthGrid L i,llnDepthGrid_mem_unitInterval L i⟩
  let r := Real.sqrt (L.val : ℝ)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  let m : Measure X := ρ.map Prod.fst
  haveI : IsProbabilityMeasure m := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  obtain ⟨B,hB,hFB⟩ := finite_forwardState_fixedWidth_lipschitz L hReg i
  obtain ⟨_,Cq,_,_,hCq,_,hZ⟩ := h.time_estimates hρ hReg
  have hP (ta : A) :
      P ta =ᵐ[m] forwardGridFluctuation L V φ (F ta) (z ta.1) i :=
    MemLp.coeFn_toLp _
  have hNorm (ta tb : A) :
      ‖P ta-P tb‖ ≤ r * (B*‖F ta-F tb‖ + Cq*|(ta.1:ℝ)-tb.1|) := by
    let M := r * (B*‖F ta-F tb‖ + Cq*|(ta.1:ℝ)-tb.1|)
    have hM : 0 ≤ M := by positivity
    have hbound := Lp.norm_le_of_ae_bound (f:=P ta - P tb) hM (by
      filter_upwards [Lp.coeFn_sub (P ta) (P tb),hP ta,hP tb] with x hx hta htb
      rw [hx, Pi.sub_apply, hta,htb]
      change ‖r • (forwardState L φ (F ta) (V x) i-z ta.1 s x) -
          r • (forwardState L φ (F tb) (V x) i-z tb.1 s x)‖ ≤ M
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr, sub_sub_sub_comm]
      apply mul_le_mul_of_nonneg_left _ hr
      exact (norm_sub_le _ _).trans (add_le_add (hFB _ _ _) (hZ _ ta.1.property _ tb.1.property |>.2.1 s x)))
    change ‖P ta - P tb‖ ≤ _ at hbound
    have hmOne : measureUnivNNReal (ρ.map Prod.fst) = 1 := by
      change measureUnivNNReal m = 1
      simp [measureUnivNNReal]
    rwa [hmOne,NNReal.coe_one,Real.one_rpow,one_mul] at hbound
  apply continuous_iff_continuousAt.2
  intro tb
  apply tendsto_iff_norm_sub_tendsto_zero.2
  apply squeeze_zero (fun _ => norm_nonneg _) (fun ta => hNorm ta tb)
  have hC : Continuous (fun ta : A => r *
      (B*‖F ta-F tb‖ + Cq*|(ta.1:ℝ)-tb.1|)) :=
    continuous_const.mul ((continuous_const.mul ((N.trained_continuous L).sub continuous_const).norm).add
      (continuous_const.mul ((continuous_subtype_val.comp continuous_fst).sub continuous_const).abs))
  have hc := hC.continuousAt (x:=tb)
  change Tendsto _ _ (𝓝 (r * (B*‖F tb-F tb‖ + Cq*|(tb.1:ℝ)-tb.1|))) at hc
  simpa only [sub_self,norm_zero,abs_zero,mul_zero,add_zero] using hc

set_option maxRecDepth 4096 in
/-- The literal terminal path entering the forward marginal of (48). -/
noncomputable def nativeTerminalPredictionPath
    {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z} {hφ : ContDiff ℝ 1 (Function.uncurry φ)}
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    (N : NativeFluctuationFamily T ρ hρ V φ hφ z p)
    (L : ℕ+) (a : Fin L → Θ) : ResponsePath T (ForwardDataHilbert ρ) :=
  ⟨fun t => nativeTrainingForwardClass hρ h hReg N t L a (Fin.last L.val),
    (nativeTrainingForwardClass_joint_continuous hρ h hReg N L (Fin.last L.val)).comp
      (continuous_id.prodMk continuous_const)⟩

set_option maxRecDepth 4096 in
/-- No arbitrary choice of a path representative or path measurability
assumption is needed for the native terminal-law pushforward. -/
theorem continuous_nativeTerminalPredictionPath
    {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z} {hφ : ContDiff ℝ 1 (Function.uncurry φ)}
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    (N : NativeFluctuationFamily T ρ hρ V φ hφ z p)
    (L : ℕ+) :
    Continuous (nativeTerminalPredictionPath hρ h hReg N L) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (nativeTrainingForwardClass_joint_continuous hρ h hReg N L (Fin.last L.val)).comp continuous_swap

end CompositionalNetwork.CLT
