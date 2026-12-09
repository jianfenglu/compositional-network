import CompositionalNetwork.CLT.Proposition43
import CompositionalNetwork.CLT.ActualStateAdjointCross

/-! The three native sampled state multipliers in (224),(227),
with strong enough (operator-norm) first-label continuity. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal

private theorem continuous_of_norm_sub_le_pullback
    {A V W : Type*} [TopologicalSpace A] [NormedAddCommGroup V] [NormedAddCommGroup W]
    (u : A → V) (v : A → W) (hu : Continuous u) {C : ℝ}
    (h : ∀ a b, ‖v a-v b‖ ≤ C*‖u a-u b‖) :
    Continuous v := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hb : Tendsto (fun b => C*dist (u b) (u a)) (𝓝 a) (𝓝 0) := by
    have hcc : Continuous (fun b => C*dist (u b) (u a)) :=
      (continuous_const (y:=C)).mul (hu.dist (continuous_const (y:=u a)))
    have hh := hcc.continuousAt (x:=a)
    simpa only [ContinuousAt,dist_self,mul_zero] using hh
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun b => by simpa only [dist_eq_norm] using h b a) hb

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

omit [NormedSpace ℝ X] [CompleteSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [SecondCountableTopology Θ] in
/-- Two sampled copies of the same literal Jacobian: the forward multiplier
and its pointwise outgoing-adjoint transpose. -/
theorem exists_weightedSampledStateMultipliers
    (ρ : Measure (X × Z)) [IsProbabilityMeasure ρ]
    {φ : Z → Θ → Z} {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    (z : X → Z) (G : Θ → Θ) (hz : Continuous z) (hG : Continuous G) :
    ∃ (J : Θ → ForwardDataHilbert ρ →L[ℝ] ForwardDataHilbert ρ)
      (Jadj : Θ → AdjointDataHilbert ρ →L[ℝ] AdjointDataHilbert ρ),
      Continuous J ∧ Continuous Jadj ∧ (∀ a, ‖J a‖ ≤ (K:ℝ) ∧ ‖Jadj a‖ ≤ (K:ℝ)) ∧
      (∀ a g, J a g =ᵐ[ρ.map Prod.fst] fun x => continuumStatePartial φ (z x) (G a) (g x)) ∧
      (∀ a h, Jadj a h =ᵐ[ρ] fun xy => (continuumStatePartial φ (z xy.1) (G a)).adjoint (h xy)) := by
  let J₀ (a : Θ) (x : X) := continuumStatePartial φ (z x) (G a)
  have hJm (a : Θ) : AEStronglyMeasurable (J₀ a) (ρ.map Prod.fst) :=
    ((hReg.statePartial_state_lipschitz (G a)).continuous.comp hz).aestronglyMeasurable
  have hJb (a : Θ) : ∀ᵐ x ∂ρ.map Prod.fst, ‖J₀ a x‖ ≤ (K:ℝ) :=
    ae_of_all _ fun x => hReg.state_bound (z x) (G a)
  let J₁ (a : Θ) (xy : X × Z) := (J₀ a xy.1).adjoint
  have hJm₁ (a : Θ) : AEStronglyMeasurable (J₁ a) ρ :=
    (ContinuousLinearMap.adjoint.continuous.comp
      (((hReg.statePartial_state_lipschitz (G a)).continuous.comp hz).comp continuous_fst)).aestronglyMeasurable
  have hJb₁ (a : Θ) : ∀ᵐ xy ∂ρ, ‖J₁ a xy‖ ≤ (K:ℝ) := by
    refine ae_of_all _ fun xy => ?_
    simp only [J₁,ContinuousLinearMap.adjoint.norm_map]
    exact hReg.state_bound (z xy.1) (G a)
  let J (a : Θ) := l2Kernel (J₀ a) (hJm a) K.coe_nonneg (hJb a)
  let Jadj (a : Θ) := l2Kernel (J₁ a) (hJm₁ a) K.coe_nonneg (hJb₁ a)
  have hJ (a b : Θ) : ‖J a-J b‖ ≤ (K:ℝ)*‖G a-G b‖ := by
    apply norm_l2Kernel_sub_le _ _ _ _ K.coe_nonneg K.coe_nonneg (by positivity) _ _
    exact ae_of_all _ fun x => (hReg.statePartial_parameter_lipschitz (z x)).norm_sub_le (G a) (G b)
  have hJa (a b : Θ) : ‖Jadj a-Jadj b‖ ≤ (K:ℝ)*‖G a-G b‖ := by
    apply norm_l2Kernel_sub_le _ _ _ _ K.coe_nonneg K.coe_nonneg (by positivity) _ _
    refine ae_of_all _ fun xy => ?_
    simp only [J₁,← map_sub,ContinuousLinearMap.adjoint.norm_map]
    exact (hReg.statePartial_parameter_lipschitz (z xy.1)).norm_sub_le (G a) (G b)
  exact ⟨J,Jadj,continuous_of_norm_sub_le_pullback G J hG hJ,
    continuous_of_norm_sub_le_pullback G Jadj hG hJa,
    fun a => ⟨norm_l2Kernel_le _ _ _ _,norm_l2Kernel_le _ _ _ _⟩,
    fun a g => l2Kernel_ae_apply _ _ _ _ g,fun a h => l2Kernel_ae_apply _ _ _ _ h⟩

set_option maxSynthPendingDepth 3 in
omit [NormedSpace ℝ X] [CompleteSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [SecondCountableTopology Θ] in
/-- Sampled (H,B) coefficient uses the exact Hessian action on the original
joint data measure after lifting the original forward data function. -/
theorem exists_weightedSampledStateAdjointCross
    (ρ : Measure (X × Z)) [IsProbabilityMeasure ρ]
    {φ : Z → Θ → Z} (K K₃ : ℝ≥0)
    (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (h₂ : ∀ q, ‖stateStatePartial φ q‖ ≤ (K:ℝ))
    (z : X → Z) (p : X × Z → Z) (G : Θ → Θ)
    (hz : Continuous z) (hp : Continuous p) (hG : Continuous G)
    {M : ℝ} (hM : 0 ≤ M) (hpB : ∀ᵐ xy ∂ρ, ‖p xy‖ ≤ M) :
    ∃ J : Θ → ForwardDataHilbert ρ →L[ℝ] AdjointDataHilbert ρ,
      Continuous J ∧ (∀ a, ‖J a‖ ≤ (K:ℝ)*M) ∧
      (∀ a g, J a g =ᵐ[ρ] fun xy =>
        (stateStatePartial φ (z xy.1,G a) (g xy.1)).adjoint (p xy)) := by
  obtain ⟨C,hC⟩ := lipschitz_stateStatePartial φ K₃ h₃ hK₃
  let R (a : Θ) (xy : X × Z) := adjointAction (stateStatePartial φ (z xy.1,G a)) (p xy)
  have hc (a : Θ) : AEStronglyMeasurable (R a) ρ := by
    have hzG : Continuous (fun xy : X × Z => ((z xy.1,G a) : Z × Θ)) :=
      (hz.comp continuous_fst).prodMk continuous_const
    exact (continuous_adjointAction.comp ((hC.continuous.comp hzG).prodMk hp)).aestronglyMeasurable
  have hb (a : Θ) : ∀ᵐ xy ∂ρ, ‖R a xy‖ ≤ (K:ℝ)*M := by
    filter_upwards [hpB] with xy hu
    exact (norm_adjointAction_le _ _).trans (mul_le_mul (h₂ _) hu (norm_nonneg _) K.coe_nonneg)
  let J₀ (a : Θ) := l2Kernel (R a) (hc a) (mul_nonneg K.coe_nonneg hM) (hb a)
  have hs (a b : Θ) : ‖J₀ a-J₀ b‖ ≤ ((C:ℝ)*M)*‖G a-G b‖ := by
    have hm : 0 ≤ (K:ℝ)*M := mul_nonneg K.coe_nonneg hM
    apply norm_l2Kernel_sub_le _ _ _ _ hm hm (by positivity) _ _
    filter_upwards [hpB] with xy hxy
    have hd : ‖stateStatePartial φ (z xy.1,G a)-stateStatePartial φ (z xy.1,G b)‖ ≤
        (C:ℝ)*‖G a-G b‖ := by
      simpa only [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] using
        hC.norm_sub_le (z xy.1,G a) (z xy.1,G b)
    have hdiff := norm_adjointAction_sub_le (stateStatePartial φ (z xy.1,G a))
      (stateStatePartial φ (z xy.1,G b)) (p xy) (p xy)
    simp only [sub_self,norm_zero,mul_zero,add_zero] at hdiff
    exact (hdiff.trans (mul_le_mul hd hxy (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have hJC := continuous_of_norm_sub_le_pullback G J₀ hG hs
  let J (a : Θ) := (J₀ a).comp (terminalDataLift ρ)
  -- The geometric terminal lift is an isometry in L², and its pointwise
  -- representative is exactly x = xy.1. Import the existing two declarations.
  refine ⟨J,?_,?_,?_⟩
  · exact hJC.clm_comp_const (terminalDataLift ρ)
  · intro a
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro g
    change ‖J₀ a (terminalDataLift ρ g)‖ ≤ (K:ℝ)*M*‖g‖
    apply ((J₀ a).le_opNorm _).trans
    rw [norm_terminalDataLift]
    exact mul_le_mul_of_nonneg_right (norm_l2Kernel_le _ _ _ _) (norm_nonneg _)
  · intro a g
    filter_upwards [l2Kernel_ae_apply (R a) (hc a) (mul_nonneg K.coe_nonneg hM) (hb a) (terminalDataLift ρ g),
      terminalDataLift_ae_apply ρ g] with xy hJ hG
    change J₀ a (terminalDataLift ρ g) xy = _
    change J₀ a (terminalDataLift ρ g) xy = R a xy (terminalDataLift ρ g xy) at hJ
    rw [hJ,hG]
    exact adjointAction_apply _ _ _

end CompositionalNetwork.CLT
