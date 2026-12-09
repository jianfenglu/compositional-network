import CompositionalNetwork.CLT.ActualProfiles
import CompositionalNetwork.CLT.ProfileCentering

/-! The true forward/adjoint pair under one label in the Hilbert sum. -/
namespace CompositionalNetwork
open MeasureTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace

section Lp
variable {D A E : Type*} [MeasurableSpace D]
variable [NormedAddCommGroup E]

private theorem norm_toLp_le_of_bound
    (ρ : Measure D) [IsProbabilityMeasure ρ]
    {f : D → E} (hf : MemLp f 2 ρ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ᵐ x ∂ρ, ‖f x‖ ≤ B) : ‖hf.toLp f‖ ≤ B := by
  have H : ∀ᵐ x ∂ρ, ‖hf.toLp f x‖ ≤ B := by
    filter_upwards [hf.coeFn_toLp, h] with x hx hb
    simpa only [hx] using hb
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hB H

variable [PseudoMetricSpace A]

private theorem lipschitzWith_toLp_of_ae
    (ρ : Measure D) [IsProbabilityMeasure ρ] (F : A → D → E)
    (hF : ∀ a, MemLp (F a) 2 ρ) (C : ℝ≥0)
    (hL : ∀ a b, ∀ᵐ x ∂ρ, ‖F a x - F b x‖ ≤ (C : ℝ) * dist a b) :
    LipschitzWith C (fun a => (hF a).toLp (F a)) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [dist_eq_norm, ← (hF a).toLp_sub (hF b)]
  exact norm_toLp_le_of_bound ρ _ (mul_nonneg C.coe_nonneg dist_nonneg) (hL a b)

end Lp

section Joint
variable {X Z Θ : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable [MeasurableSpace (Z →L[ℝ] Z)] [BorelSpace (Z →L[ℝ] Z)]
  [SecondCountableTopology (Z →L[ℝ] Z)]

set_option maxHeartbeats 800000 in
/-- Section 4.1 / Appendix C.1: the genuine two-component profile can be
chosen jointly from one actual characteristic. Its label readout is
continuous, uniformly bounded in the Hilbert norm, and all inner
readouts have zero mean under the actual one-depth initialization law.
This does not assert training-time/depth regularity or a Gaussian limit. -/
theorem exists_actual_jointSamplingProfile
    {T : ℝ} (hT : 0 ≤ T) {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ]
    (hρ : IsCompact ρ.support) {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p) :
    ∃ (G : ℝ → Depth → Θ → Θ)
      (F : Icc (0 : ℝ) T → Depth → Θ → SamplingProfileSpace ρ) (M : ℝ),
      0 ≤ M ∧
      (∀ s a, G 0 s a = a) ∧
      (∀ s a t, t ∈ Icc (0 : ℝ) T → HasDerivWithinAt (fun u => G u s a)
        (continuumCoordinateVelocity ρ φ (z t) (p t) s (G t s a)) (Icc 0 T) t) ∧
      (∀ t : Icc (0 : ℝ) T, ∀ s a, ∃
        (hZ : MemLp (forwardSamplingProfile φ (μ t) (z t) (G t) s a) 2 (ρ.map Prod.fst))
        (hP : MemLp (adjointSamplingProfile φ (μ t) (z t) (p t) (G t) s a) 2 ρ),
        F t s a = jointSamplingProfile ρ φ (μ t) (z t) (p t) (G t) s a hZ hP) ∧
      (∀ t s, Continuous (F t s)) ∧ (∀ t s a, ‖F t s a‖ ≤ M) ∧
      (∀ t s k, (∫ a, ⟪F t s a, k⟫_ℝ ∂depthMarginal μ₀ s) = 0) := by
  obtain ⟨_, C, G, _, _, hG0, hGD, hGS, _, hGC, hLaw⟩ := h.actual_coordinateCharacteristic hT hρ K hReg
  obtain ⟨MZ, MP, hMZ, hMP, hBounds⟩ := actualSamplingProfiles_memLp_of_compact hρ hReg h G
  obtain ⟨M, hM⟩ := exists_fixedProfile_common_adjoint_envelope ρ hρ V K
  let ν := ρ.map Prod.fst
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  let qZ (t : Icc (0 : ℝ) T) (s : Depth) (a : Θ) :=
    forwardSamplingProfile φ (μ t) (z t) (G t) s a
  let qP (t : Icc (0 : ℝ) T) (s : Depth) (a : Θ) :=
    adjointSamplingProfile φ (μ t) (z t) (p t) (G t) s a
  let hZ (t : Icc (0 : ℝ) T) (s : Depth) (a : Θ) : MemLp (qZ t s a) 2 ν :=
    (hBounds t t.property s a).2.2.1
  let hP (t : Icc (0 : ℝ) T) (s : Depth) (a : Θ) : MemLp (qP t s a) 2 ρ :=
    (hBounds t t.property s a).2.2.2
  let F (t : Icc (0 : ℝ) T) (s : Depth) (a : Θ) : SamplingProfileSpace ρ :=
    jointSamplingProfile ρ φ (μ t) (z t) (p t) (G t) s a (hZ t s a) (hP t s a)
  let L : ℝ≥0 := Real.toNNReal (Real.exp (C * T))
  have hL : (L : ℝ) = Real.exp (C * T) := Real.coe_toNNReal _ (Real.exp_nonneg _)
  have hLG (t : Icc (0 : ℝ) T) (s : Depth) : LipschitzWith L (G t s) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa only [dist_eq_norm, hL, sub_self, abs_zero, add_zero, mul_comm] using
      hGS t t.property s s a b
  have hCG (t : Icc (0 : ℝ) T) (s : Depth) : Continuous (G t s) := (hLG t s).continuous
  refine ⟨G, F, MZ + MP, add_nonneg hMZ hMP, hG0, hGD,
    (fun t s a => ⟨hZ t s a, hP t s a, rfl⟩), ?_, ?_, ?_⟩
  · intro t s
    have hzC : Continuous (fun a => (hZ t s a).toLp (qZ t s a)) := by
      apply (lipschitzWith_toLp_of_ae ν (qZ t s) (hZ t s) (K * L) ?_).continuous
      intro a b
      apply Filter.Eventually.of_forall
      intro x
      change ‖(φ (z t s x) (G t s a) - _) - (φ (z t s x) (G t s b) - _)‖ ≤ _
      rw [sub_sub_sub_cancel_right]
      have H := (hReg.parameter_lipschitz (z t s x)).norm_sub_le (G t s a) (G t s b)
      simpa only [NNReal.coe_mul, mul_assoc, dist_eq_norm] using
        H.trans (mul_le_mul_of_nonneg_left ((hLG t s).norm_sub_le a b) K.coe_nonneg)
    have hpC : Continuous (fun a => (hP t s a).toLp (qP t s a)) := by
      apply (lipschitzWith_toLp_of_ae ρ (qP t s) (hP t s) (K * L * M) ?_).continuous
      intro a b
      obtain ⟨hzB, hpB⟩ := finiteSolution_profile_bounds h K hReg t t.property
      filter_upwards [hM (z t) (p t) hzB hpB] with xy hxy
      let J := continuumStatePartial φ (z t s xy.1)
      let A := averagedStateJacobian φ (μ t) s (z t s xy.1)
      let w := p t s xy.1 xy.2
      change ‖(J (G t s a) - A).adjoint w - (J (G t s b) - A).adjoint w‖ ≤ _
      simp only [map_sub, ContinuousLinearMap.sub_apply, sub_sub_sub_cancel_right]
      rw [← ContinuousLinearMap.sub_apply, ← map_sub]
      apply ((J (G t s a) - J (G t s b)).adjoint.le_opNorm w).trans
      rw [ContinuousLinearMap.adjoint.norm_map]
      have hJ : ‖J (G t s a) - J (G t s b)‖ ≤ (K : ℝ) * ((L : ℝ) * ‖a - b‖) :=
        ((hReg.statePartial_parameter_lipschitz _).norm_sub_le _ _).trans
          (mul_le_mul_of_nonneg_left ((hLG t s).norm_sub_le a b) K.coe_nonneg)
      simpa only [NNReal.coe_mul, dist_eq_norm, mul_left_comm, mul_comm, mul_assoc] using
        mul_le_mul hJ (hxy s) (norm_nonneg _) (by positivity)
    exact (WithLp.prod_continuous_toLp _ _ _).comp (hzC.prodMk hpC)
  · intro t s a
    have hZI : ‖(hZ t s a).toLp (qZ t s a)‖ ≤ MZ :=
      norm_toLp_le_of_bound ν _ hMZ (hBounds t t.property s a).1
    have hPI : ‖(hP t s a).toLp (qP t s a)‖ ≤ MP :=
      norm_toLp_le_of_bound ρ _ hMP (hBounds t t.property s a).2.1
    change ‖WithLp.toLp (2 : ℝ≥0∞) ((hZ t s a).toLp _, (hP t s a).toLp _)‖ ≤ _
    apply le_trans ?_ (add_le_add hZI hPI)
    let u := (hZ t s a).toLp (qZ t s a)
    let v := (hP t s a).toLp (qP t s a)
    let x : SamplingProfileSpace ρ := WithLp.toLp 2 (u, (0 : Lp Z 2 ρ))
    let y : SamplingProfileSpace ρ := WithLp.toLp 2 ((0 : Lp Z 2 (ρ.map Prod.fst)), v)
    change ‖WithLp.toLp (2 : ℝ≥0∞) (u,v)‖ ≤ ‖u‖ + ‖v‖
    have he : WithLp.toLp (2 : ℝ≥0∞) (u,v) = x + y := by
      apply WithLp.ofLp_injective
      simp [x, y]
    rw [he]
    simpa [x, y] using norm_add_le x y
  · intro t s k
    obtain ⟨hJCz, hJCp⟩ := actualSamplingProfiles_joint_continuous hReg h t t.property (G t) s (hCG t s)
    have hcz : ∀ x, (∫ a, qZ t s a x ∂depthMarginal μ₀ s) = 0 :=
      integral_forwardSamplingProfile_eq_zero hReg μ₀ (μ t) (G t) s
        (hCG t s).measurable (hLaw t t.property s) (z t)
    have hcp : ∀ xy, (∫ a, qP t s a xy ∂depthMarginal μ₀ s) = 0 :=
      integral_adjointSamplingProfile_eq_zero hReg μ₀ (μ t) (G t) s
        (hCG t s).measurable (hLaw t t.property s) (z t) (p t)
    have hProjZ := integral_inner_toLp_eq_zero_of_pointwise_centering (depthMarginal μ₀ s) ν
      (qZ t s) hJCz.measurable (hZ t s) (fun a => (hBounds t t.property s a).1) hcz
      (WithLp.ofLp k).1
    have hProjP := integral_inner_toLp_eq_zero_of_pointwise_centering (depthMarginal μ₀ s) ρ
      (qP t s) hJCp.measurable (hP t s) (fun a => (hBounds t t.property s a).2.1) hcp
      (WithLp.ofLp k).2
    change (∫ a, ⟪WithLp.toLp 2 ((hZ t s a).toLp _, (hP t s a).toLp _), k⟫_ℝ
      ∂depthMarginal μ₀ s) = 0
    simp only [WithLp.prod_inner_apply]
    rw [integral_add hProjZ.2 hProjP.2, hProjZ.1, hProjP.1, add_zero]

end Joint
end CompositionalNetwork
