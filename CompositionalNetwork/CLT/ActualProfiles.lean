import CompositionalNetwork.CLT.ContinuumProfiles
import CompositionalNetwork.ProfileStability
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Uniform data bounds and genuine square integrability for §4.1. -/

namespace CompositionalNetwork
open MeasureTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace

section Average
variable {E F A : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace A]

omit [NormedSpace ℝ E] [CompleteSpace F] in
/-- Integrating a bounded-in-label family preserves its uniform state
Lipschitz constant. This is used for each original marginal average. -/
private theorem lipschitzWith_integral_of_family
    (ν : Measure A) [IsProbabilityMeasure ν] {K : ℝ≥0} (f : E → A → F)
    (hI : ∀ x, Integrable (f x) ν) (hL : ∀ a, LipschitzWith K (fun x => f x a)) :
    LipschitzWith K (fun x => ∫ a, f x a ∂ν) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  rw [← integral_sub (hI x) (hI y)]
  simpa using (norm_integral_le_of_norm_le_const (μ := ν) (C := (K : ℝ) * ‖x - y‖)
    (Eventually.of_forall fun a => (hL a).norm_sub_le x y))

end Average

section Original
variable {X Z Θ : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable [SecondCountableTopology (Z →L[ℝ] Z)]

/-- The two original data functions define genuine L² classes uniformly
in time, depth and label, with no bounded-support assumption on Θ or
the initial parameter paths. C.1(i), regularity of the data sections. -/
theorem actualSamplingProfiles_memLp_of_compact
    {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z} {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (G : ℝ → Depth → Θ → Θ) :
    ∃ MZ MP : ℝ, 0 ≤ MZ ∧ 0 ≤ MP ∧
    ∀ (t : ℝ), t ∈ Icc (0 : ℝ) T → ∀ (s : Depth) (a : Θ),
      (∀ᵐ x ∂(ρ.map Prod.fst), ‖forwardSamplingProfile φ (μ t) (z t) (G t) s a x‖ ≤ MZ) ∧
      (∀ᵐ xy ∂ρ, ‖adjointSamplingProfile φ (μ t) (z t) (p t) (G t) s a xy‖ ≤ MP) ∧
      MemLp (forwardSamplingProfile φ (μ t) (z t) (G t) s a) 2 (ρ.map Prod.fst) ∧
      MemLp (adjointSamplingProfile φ (μ t) (z t) (p t) (G t) s a) 2 ρ := by
  obtain ⟨M, hM⟩ := exists_fixedProfile_common_adjoint_envelope ρ hρ V K
  let w (xy : X × Z) := ‖V xy.1‖
  have hw : Continuous w := (V.continuous.comp continuous_fst).norm
  obtain ⟨R, hR⟩ := hρ.bddAbove_image hw.continuousOn
  let R₀ := max 0 R
  let MZ := 2 * (K : ℝ) * (R₀ * Real.exp (K : ℝ))
  let MP := 2 * (K : ℝ) * (M : ℝ)
  have hR₀ : 0 ≤ R₀ := le_max_left _ _
  have hV : ∀ᵐ x ∂(ρ.map Prod.fst), ‖V x‖ ≤ R₀ := by
    apply (ae_map_iff measurable_fst.aemeasurable (V.continuous.norm.measurable measurableSet_Iic)).2
    filter_upwards [ρ.support_mem_ae] with xy hxy
    exact (hR ⟨xy, hxy, rfl⟩).trans (le_max_right _ _)
  letI : IsProbabilityMeasure (ρ.map Prod.fst) := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  refine ⟨MZ, MP, by dsimp [MZ]; positivity, by dsimp [MP]; positivity, ?_⟩
  intro t ht s a
  letI : IsProbabilityMeasure (μ t) := h.isProbabilityMeasure ⟨t, ht⟩
  obtain ⟨hzBound, hpBound⟩ := finiteSolution_profile_bounds h K hReg t ht
  have hPC : ∀ᵐ xy ∂ρ, ∀ r : Depth, ‖p t r xy.1 xy.2‖ ≤ (M : ℝ) :=
    hM (z t) (p t) hzBound hpBound
  have hz : Continuous (fun x : X => z t s x) :=
    continuumForward_continuous_data (μ t) K hReg.state_lipschitz hReg.parameter_lipschitz
      hReg.zero (h.forward t ht) s
  have hp : Continuous (fun xy : X × Z => p t s xy.1 xy.2) :=
    continuumAdjoint_continuous_data (μ t) K hReg.state_lipschitz hReg.parameter_lipschitz
      hReg.zero hReg.statePartial_state_lipschitz hReg.statePartial_parameter_lipschitz
      hReg.state_bound (h.forward t ht) (h.adjoint t ht) hpBound s
  let m := depthMarginal (μ t) s
  let F : Z → Z := fun v => averagedResidual φ (μ t) s v
  let A : Z → (Z →L[ℝ] Z) := fun v => averagedStateJacobian φ (μ t) s v
  have hfNorm (v : Z) (b : Θ) : ‖φ v b‖ ≤ (K : ℝ) * ‖v‖ := by
    simpa only [hReg.zero b, sub_zero] using (hReg.state_lipschitz b).norm_sub_le v 0
  have hFInt (v : Z) : Integrable (φ v) m :=
    Integrable.of_bound (hReg.parameter_lipschitz v).continuous.aestronglyMeasurable _
      (Eventually.of_forall (hfNorm v))
  have hAInt (v : Z) : Integrable (continuumStatePartial φ v) m :=
    Integrable.of_bound (hReg.statePartial_parameter_lipschitz v).continuous.aestronglyMeasurable _
      (Eventually.of_forall (hReg.state_bound v))
  have hF (v : Z) : F v = ∫ b, φ v b ∂m :=
    averagedResidual_eq_marginal φ (μ t) s v (hReg.parameter_lipschitz v).continuous
  have hA (v : Z) : A v = ∫ b, continuumStatePartial φ v b ∂m :=
    averagedStateJacobian_eq_marginal φ (μ t) s v (hReg.statePartial_parameter_lipschitz v).continuous
  have hFL : LipschitzWith K F := by
    rw [funext hF]
    exact lipschitzWith_integral_of_family m φ hFInt hReg.state_lipschitz
  have hAL : LipschitzWith K A := by
    rw [funext hA]
    exact lipschitzWith_integral_of_family m _ hAInt hReg.statePartial_state_lipschitz
  have hFN (v : Z) : ‖F v‖ ≤ (K : ℝ) * ‖v‖ := by
    rw [hF]
    simpa using norm_integral_le_of_norm_le_const (μ := m) (Eventually.of_forall (hfNorm v))
  have hAN (v : Z) : ‖A v‖ ≤ (K : ℝ) := by
    rw [hA]
    simpa using norm_integral_le_of_norm_le_const (μ := m) (Eventually.of_forall (hReg.state_bound v))
  have hFC : Continuous (forwardSamplingProfile φ (μ t) (z t) (G t) s a) :=
    ((hReg.state_lipschitz (G t s a)).continuous.comp hz).sub (hFL.continuous.comp hz)
  let P : X × Z → (Z →L[ℝ] Z) := fun xy =>
    continuumStatePartial φ (z t s xy.1) (G t s a) - A (z t s xy.1)
  have hP' : Continuous P :=
    ((hReg.statePartial_state_lipschitz (G t s a)).continuous.comp (hz.comp continuous_fst)).sub
      (hAL.continuous.comp (hz.comp continuous_fst))
  have hAPC : Continuous (adjointSamplingProfile φ (μ t) (z t) (p t) (G t) s a) :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Z) (F := Z)).continuous.comp hP').clm_apply hp
  have hFB : ∀ᵐ x ∂(ρ.map Prod.fst), ‖forwardSamplingProfile φ (μ t) (z t) (G t) s a x‖ ≤ MZ := by
    filter_upwards [hV] with x hx
    have hzb : ‖z t s x‖ ≤ R₀ * Real.exp (K : ℝ) := (hzBound s x).trans
      (mul_le_mul hx (Real.exp_le_exp.mpr (by
        calc (K : ℝ) * (s : ℝ) ≤ (K : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left s.property.2 K.coe_nonneg
             _ = (K : ℝ) := mul_one _)) (Real.exp_nonneg _) hR₀)
    apply (norm_sub_le _ _).trans
    apply (add_le_add (hfNorm _ _) (hFN _)).trans
    dsimp only [MZ]
    nlinarith only [mul_le_mul_of_nonneg_left hzb K.coe_nonneg]
  have hPB : ∀ᵐ xy ∂ρ, ‖adjointSamplingProfile φ (μ t) (z t) (p t) (G t) s a xy‖ ≤ MP := by
    filter_upwards [hPC] with xy hxy
    change ‖(P xy).adjoint (p t s xy.1 xy.2)‖ ≤ MP
    apply ((P xy).adjoint.le_opNorm _).trans
    rw [ContinuousLinearMap.adjoint.norm_map]
    have hB : ‖P xy‖ ≤ 2 * (K : ℝ) := by
      apply (norm_sub_le _ _).trans
      exact (add_le_add (hReg.state_bound _ _) (hAN _)).trans_eq (by ring)
    exact mul_le_mul hB (hxy s) (norm_nonneg _) (by positivity)
  exact ⟨hFB, hPB, MemLp.of_bound hFC.aestronglyMeasurable _ hFB,
    MemLp.of_bound hAPC.aestronglyMeasurable _ hPB⟩


omit [BorelSpace X] [SecondCountableTopology X] [BorelSpace Z] in
/-- At a fixed training time and depth, the exact profiles are jointly
continuous in the initial label and data. This is stronger than merely
measurability of each separate data section and supplies the Fubini step. -/
theorem actualSamplingProfiles_joint_continuous
    {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ]
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z} {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (G : Depth → Θ → Θ)
    (s : Depth) (hG : Continuous (G s)) :
    Continuous (fun ax : Θ × X => forwardSamplingProfile φ (μ t) (z t) G s ax.1 ax.2) ∧
    Continuous (fun ax : Θ × (X × Z) =>
      adjointSamplingProfile φ (μ t) (z t) (p t) G s ax.1 ax.2) := by
  letI : IsProbabilityMeasure (μ t) := h.isProbabilityMeasure ⟨t, ht⟩
  obtain ⟨_, hpBound⟩ := finiteSolution_profile_bounds h K hReg t ht
  have hz : Continuous (fun x : X => z t s x) :=
    continuumForward_continuous_data (μ t) K hReg.state_lipschitz hReg.parameter_lipschitz
      hReg.zero (h.forward t ht) s
  have hp : Continuous (fun xy : X × Z => p t s xy.1 xy.2) :=
    continuumAdjoint_continuous_data (μ t) K hReg.state_lipschitz hReg.parameter_lipschitz
      hReg.zero hReg.statePartial_state_lipschitz hReg.statePartial_parameter_lipschitz
      hReg.state_bound (h.forward t ht) (h.adjoint t ht) hpBound s
  let m := depthMarginal (μ t) s
  let F : Z → Z := fun v => averagedResidual φ (μ t) s v
  let A : Z → (Z →L[ℝ] Z) := fun v => averagedStateJacobian φ (μ t) s v
  have hFInt (v : Z) : Integrable (φ v) m := Integrable.of_bound
    (hReg.parameter_lipschitz v).continuous.aestronglyMeasurable ((K : ℝ) * ‖v‖)
    (Eventually.of_forall fun b => by
      simpa only [hReg.zero b, sub_zero] using (hReg.state_lipschitz b).norm_sub_le v 0)
  have hAInt (v : Z) : Integrable (continuumStatePartial φ v) m :=
    Integrable.of_bound (hReg.statePartial_parameter_lipschitz v).continuous.aestronglyMeasurable _
      (Eventually.of_forall (hReg.state_bound v))
  have hF (v : Z) : F v = ∫ b, φ v b ∂m :=
    averagedResidual_eq_marginal φ (μ t) s v (hReg.parameter_lipschitz v).continuous
  have hA (v : Z) : A v = ∫ b, continuumStatePartial φ v b ∂m :=
    averagedStateJacobian_eq_marginal φ (μ t) s v (hReg.statePartial_parameter_lipschitz v).continuous
  have hFL : LipschitzWith K F := by
    rw [funext hF]
    exact lipschitzWith_integral_of_family m φ hFInt hReg.state_lipschitz
  have hAL : LipschitzWith K A := by
    rw [funext hA]
    exact lipschitzWith_integral_of_family m _ hAInt hReg.statePartial_state_lipschitz
  have hJC : Continuous (Function.uncurry (continuumStatePartial φ)) := by
    have hC1 : ContDiff ℝ 1
      (Function.uncurry (fun (q : Z × Θ) (u : Z) => φ u q.2)) :=
      (hReg.smooth.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).comp
        (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    exact (hC1.fderiv (n := 0) (g := Prod.fst) contDiff_fst (by decide)).continuous
  constructor
  · exact (hReg.smooth.continuous.comp ((hz.comp continuous_snd).prodMk (hG.comp continuous_fst))).sub
      (hFL.continuous.comp (hz.comp continuous_snd))
  · have hy : Continuous (fun ax : Θ × (X × Z) => z t s ax.2.1) :=
      hz.comp (continuous_fst.comp continuous_snd)
    have hB : Continuous (fun ax : Θ × (X × Z) =>
        continuumStatePartial φ (z t s ax.2.1) (G s ax.1) - A (z t s ax.2.1)) :=
      (hJC.comp (hy.prodMk (hG.comp continuous_fst))).sub (hAL.continuous.comp hy)
    exact ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Z) (F := Z)).continuous.comp hB).clm_apply
      (hp.comp continuous_snd)

end Original
end CompositionalNetwork
