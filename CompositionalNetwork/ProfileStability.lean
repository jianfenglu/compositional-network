module

public import CompositionalNetwork.FixedProfile
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Support

/-! # Same-label stability of the prescribed continuum fields
A comparison on a common probability space suffices for the constructive
fixed point, which iterates displacements of the same initial paths.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace CompositionalNetwork

variable {Ω S Θ E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup S]

/-- When both laws are produced by the same label, a deterministic
coordinate-error bound compares averages of a bounded two-input field. -/
theorem norm_coupledDepthAverage_sub_le
    (ξ : Measure Ω) [IsProbabilityMeasure ξ]
    (a b : Ω → ParameterPath Θ) (ha : Measurable a) (hb : Measurable b)
    (F : S → Θ → E) (K : ℝ≥0)
    (hFs : ∀ u, LipschitzWith K (fun x => F x u))
    (hFt : ∀ x, LipschitzWith K (F x))
    (hFbound : ∀ x, ∃ M : ℝ, ∀ u, ‖F x u‖ ≤ M)
    (s : Depth) (δ : ℝ)
    (hδ : ∀ᵐ ω ∂ξ, ‖a ω s - b ω s‖ ≤ δ) (x y : S) :
    ‖(∫ γ, F x (γ s) ∂(ξ.map a)) - ∫ γ, F y (γ s) ∂(ξ.map b)‖
      ≤ (K : ℝ) * (‖x - y‖ + δ) := by
  have ha' : AEStronglyMeasurable (fun γ : ParameterPath Θ => F x (γ s)) (ξ.map a) :=
    ((hFt x).continuous.stronglyMeasurable.comp_measurable (measurable_depthEval s)).aestronglyMeasurable
  have hb' : AEStronglyMeasurable (fun γ : ParameterPath Θ => F y (γ s)) (ξ.map b) :=
    ((hFt y).continuous.stronglyMeasurable.comp_measurable (measurable_depthEval s)).aestronglyMeasurable
  obtain ⟨Mx, hMx⟩ := hFbound x
  obtain ⟨My, hMy⟩ := hFbound y
  have haI : Integrable (fun ω => F x (a ω s)) ξ :=
    Integrable.of_bound (ha'.comp_measurable ha) Mx
      (Eventually.of_forall (fun ω => hMx (a ω s)))
  have hbI : Integrable (fun ω => F y (b ω s)) ξ :=
    Integrable.of_bound (hb'.comp_measurable hb) My
      (Eventually.of_forall (fun ω => hMy (b ω s)))
  rw [integral_map ha.aemeasurable ha', integral_map hb.aemeasurable hb',
    ← integral_sub haI hbI]
  have hInt : ∀ᵐ ω ∂ξ, ‖F x (a ω s) - F y (b ω s)‖ ≤ (K : ℝ) * (‖x - y‖ + δ) := by
    filter_upwards [hδ] with ω hω
    calc
      ‖F x (a ω s) - F y (b ω s)‖
        ≤ ‖F x (a ω s) - F y (a ω s)‖ + ‖F y (a ω s) - F y (b ω s)‖ := by
        simpa only [sub_add_sub_cancel] using
          norm_add_le (F x (a ω s) - F y (a ω s)) (F y (a ω s) - F y (b ω s))
      _ ≤ (K : ℝ) * ‖x - y‖ + K * ‖a ω s - b ω s‖ :=
        add_le_add ((hFs (a ω s)).norm_sub_le x y) ((hFt y).norm_sub_le _ _)
      _ ≤ (K : ℝ) * (‖x - y‖ + δ) := by
        rw [mul_add]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hω K.coe_nonneg)
  simpa using norm_integral_le_of_norm_le_const hInt

/-- Unit-interval forced Grönwall bound without a nonzero-rate premise. -/
theorem unitInterval_norm_le_of_bounded_derivative
    {f f' : ℝ → E} (hf : ∀ t ∈ unitInterval, HasDerivWithinAt f (f' t) unitInterval t)
    {L D ε : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (h0 : ‖f 0‖ ≤ D)
    (hB : ∀ t ∈ unitInterval, ‖f' t‖ ≤ L * ‖f t‖ + ε)
    (s : Depth) :
    ‖f s‖ ≤ (D + ε) * Real.exp (L + 1) := by
  have hL' : 1 ≤ L + 1 := by linarith
  have hg :=
    norm_le_gronwallBound_of_norm_deriv_right_le
      (K := L + 1) (HasDerivWithinAt.continuousOn hf)
      (fun t ht => depth_hasDerivWithinAt_Ici ht (hf t (Ico_subset_Icc_self ht))) h0
      (fun t ht => (hB t (Ico_subset_Icc_self ht)).trans (by
        gcongr
        linarith)) s s.property
  rw [sub_zero, gronwallBound_of_K_ne_0 (by linarith : L + 1 ≠ 0)] at hg
  have h1 : Real.exp ((L + 1) * (s : ℝ)) ≤ Real.exp (L + 1) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (show 0 ≤ L + 1 by linarith) (sub_nonneg.mpr s.property.2)]
  have h2 : ε / (L + 1) ≤ ε := by
    rw [div_le_iff₀ (by linarith : 0 < L + 1)]
    nlinarith only [mul_nonneg hε hL]
  have h3 : 0 ≤ Real.exp ((L + 1) * (s : ℝ)) - 1 := by
    apply sub_nonneg.mpr
    exact Real.one_le_exp (mul_nonneg (by linarith) s.property.1)
  apply hg.trans
  rw [add_mul]
  apply add_le_add (mul_le_mul_of_nonneg_left h1 hD)
  exact (mul_le_mul_of_nonneg_right h2 h3).trans
    (mul_le_mul_of_nonneg_left (by linarith only [h1]) hε)


section Forward
variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Exact (6) comparison for two prescribed path laws coupled by the
same labels. The supremum-in-depth coupling error is an explicit bound. -/
theorem continuumForward_coupled_stability
    (ξ : Measure Ω) [IsProbabilityMeasure ξ]
    (a b : Ω → ParameterPath Θ) (ha : Measurable a) (hb : Measurable b)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z} (K : ℝ≥0)
    (hFs : ∀ u, LipschitzWith K (fun x => φ x u))
    (hFt : ∀ x, LipschitzWith K (φ x)) (hFzero : ∀ u, φ 0 u = 0)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ s : Depth, ∀ᵐ ω ∂ξ, ‖a ω s - b ω s‖ ≤ δ)
    {z₁ z₂ : ℝ → X → Z}
    (hz₁ : ContinuumForward V φ (ξ.map a) z₁)
    (hz₂ : ContinuumForward V φ (ξ.map b) z₂) (s : Depth) (x x' : X) :
    ‖z₁ s x - z₂ s x'‖ ≤ (‖V x - V x'‖ + (K : ℝ) * δ) * Real.exp (K + 1) := by
  classical
  let f' (t : ℝ) :=
    if h : t ∈ unitInterval then
      averagedResidual φ (ξ.map a) ⟨t, h⟩ (z₁ t x) -
      averagedResidual φ (ξ.map b) ⟨t, h⟩ (z₂ t x')
    else 0
  have hD (t : ℝ) (ht : t ∈ unitInterval) :
      HasDerivWithinAt (fun r => z₁ r x - z₂ r x') (f' t) unitInterval t := by
    dsimp only [f']
    rw [dif_pos ht]
    exact (hz₁.2 ⟨t, ht⟩ x).sub (hz₂.2 ⟨t, ht⟩ x')
  have hB (t : ℝ) (ht : t ∈ unitInterval) :
      ‖f' t‖ ≤ (K : ℝ) * ‖z₁ t x - z₂ t x'‖ + K * δ := by
    rw [show f' t = _ from dif_pos ht, ← mul_add]
    exact norm_coupledDepthAverage_sub_le ξ a b ha hb φ K hFs hFt
      (fun x => ⟨(K : ℝ) * ‖x‖, fun u => by
        simpa only [hFzero u, sub_zero] using (hFs u).norm_sub_le x 0⟩)
      ⟨t, ht⟩ δ (hδ ⟨t, ht⟩) _ _
  have h0 : ‖z₁ 0 x - z₂ 0 x'‖ ≤ ‖V x - V x'‖ := by rw [hz₁.1 x, hz₂.1 x']
  exact unitInterval_norm_le_of_bounded_derivative hD K.coe_nonneg (norm_nonneg _)
    (mul_nonneg K.coe_nonneg hδ0) h0 hB s

/-- The actual averaged state Jacobians obey the same common-label estimate.
The two Lipschitz hypotheses follow from the bounded second partials in
Assumption 2.2(ii). -/
theorem continuumJacobian_coupled_stability
    (ξ : Measure Ω) [IsProbabilityMeasure ξ]
    (a b : Ω → ParameterPath Θ) (ha : Measurable a) (hb : Measurable b)
    (φ : Z → Θ → Z) (K : ℝ≥0)
    (hJs : ∀ u, LipschitzWith K (fun x => fderiv ℝ (fun z => φ z u) x))
    (hJt : ∀ x, LipschitzWith K (fun u => fderiv ℝ (fun z => φ z u) x))
    (hJbound : ∀ x u, ‖fderiv ℝ (fun z => φ z u) x‖ ≤ (K : ℝ))
    (s : Depth) (δ : ℝ)
    (hδ : ∀ᵐ ω ∂ξ, ‖a ω s - b ω s‖ ≤ δ) (x y : Z) :
    ‖averagedStateJacobian φ (ξ.map a) s x - averagedStateJacobian φ (ξ.map b) s y‖
      ≤ (K : ℝ) * (‖x - y‖ + δ) :=
  norm_coupledDepthAverage_sub_le ξ a b ha hb
    (fun z u => fderiv ℝ (fun z' => φ z' u) z) K
    hJs hJt (fun x => ⟨K, hJbound x⟩) s δ hδ x y

end Forward


section Adjoint
variable {X Z W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- An operator/momentum comparison used by both the adjoint and the
actual data-integrated coordinate velocity. -/
theorem norm_adjoint_apply_sub_le (A B : W →L[ℝ] Z) (u v : Z) :
    ‖ContinuousLinearMap.adjoint A u - ContinuousLinearMap.adjoint B v‖
      ≤ ‖A‖ * ‖u - v‖ + ‖A - B‖ * ‖v‖ := by
  have hEq : ContinuousLinearMap.adjoint A u - ContinuousLinearMap.adjoint B v =
      ContinuousLinearMap.adjoint A (u - v) + ContinuousLinearMap.adjoint (A - B) v := by
    simp only [map_sub, ContinuousLinearMap.sub_apply]
    abel
  rw [hEq]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · simpa only [LinearIsometryEquiv.norm_map] using
      (ContinuousLinearMap.adjoint A).le_opNorm (u - v)
  · simpa only [LinearIsometryEquiv.norm_map] using
      (ContinuousLinearMap.adjoint (A - B)).le_opNorm v

omit [CompleteSpace Z] [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] in
/-- The averaged Jacobian is bounded by a uniform bound on the state
derivative, for any probability path law. -/
theorem continuumJacobian_norm_le (φ : Z → Θ → Z)
    (μ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ]
    {K : ℝ} (hJbound : ∀ x u, ‖fderiv ℝ (fun z => φ z u) x‖ ≤ K)
    (s : Depth) (x : Z) : ‖averagedStateJacobian φ μ s x‖ ≤ K := by
  unfold averagedStateJacobian
  simpa using norm_integral_le_of_norm_le_const
    (Eventually.of_forall (fun γ : ParameterPath Θ => hJbound x (γ s)) :
      ∀ᵐ γ ∂μ, ‖fderiv ℝ (fun z => φ z (γ s)) x‖ ≤ K)

omit [CompleteSpace Z] in
private theorem coupled_reflect_depth_derivative {g : ℝ → Z} {t : ℝ} {v : Z}
    (hg : HasDerivWithinAt g v unitInterval (1 - t)) :
    HasDerivWithinAt (fun r => g (1 - r)) (-v) unitInterval t := by
  have hd : HasDerivWithinAt (fun r : ℝ => 1 - r) (-1 : ℝ) unitInterval t :=
    ((hasDerivAt_id t).const_sub 1).hasDerivWithinAt
  have hm : MapsTo (fun r : ℝ => 1 - r) unitInterval unitInterval :=
    fun r hr => (unitInterval.symm ⟨r, hr⟩).property
  simpa only [Function.comp_apply, neg_one_smul] using hg.scomp t hd hm

omit [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] in
/-- Equation (7) is stable under changes in its forward states, averaged
Jacobian and terminal label. The hypotheses specify the *actual* coefficients,
not a new proxy adjoint. Combine with the common-label forward and Jacobian
comparison to obtain the stability required by Appendix A.1. -/
theorem continuumAdjoint_stability
    {φ : Z → Θ → Z} {μ ν : Measure (ParameterPath Θ)}
    {z₁ z₂ : ℝ → X → Z} {p₁ p₂ : ℝ → X → Z → Z}
    (hp₁ : ContinuumAdjoint φ μ z₁ p₁) (hp₂ : ContinuumAdjoint φ ν z₂ p₂)
    (x x' : X) (y y' : Z) {K B M : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hAm : ∀ s : Depth, ‖averagedStateJacobian φ μ s (z₁ s x)‖ ≤ K)
    (hAd : ∀ s : Depth,
      ‖averagedStateJacobian φ μ s (z₁ s x) - averagedStateJacobian φ ν s (z₂ s x')‖ ≤ B)
    (hPm : ∀ s : Depth, ‖p₂ s x' y'‖ ≤ M) (s : Depth) :
    ‖p₁ s x y - p₂ s x' y'‖ ≤
      (‖(z₁ 1 x - y) - (z₂ 1 x' - y')‖ + B * M) * Real.exp (K + 1) := by
  classical
  let A (s : Depth) := averagedStateJacobian φ μ s (z₁ s x)
  let A' (s : Depth) := averagedStateJacobian φ ν s (z₂ s x')
  let f (t : ℝ) := p₁ (1 - t) x y - p₂ (1 - t) x' y'
  let f' (t : ℝ) :=
    if ht : t ∈ unitInterval then
      let r := unitInterval.symm ⟨t, ht⟩
      ContinuousLinearMap.adjoint (A r) (p₁ r x y) -
        ContinuousLinearMap.adjoint (A' r) (p₂ r x' y')
    else 0
  have hf (t : ℝ) (ht : t ∈ unitInterval) : HasDerivWithinAt f (f' t) unitInterval t := by
    dsimp only [f', f]
    rw [dif_pos ht]
    have h₁ := coupled_reflect_depth_derivative (hp₁.2 (unitInterval.symm ⟨t, ht⟩) x y)
    have h₂ := coupled_reflect_depth_derivative (hp₂.2 (unitInterval.symm ⟨t, ht⟩) x' y')
    simpa only [A, A', neg_neg] using h₁.sub h₂
  have hDer (t : ℝ) (ht : t ∈ unitInterval) : ‖f' t‖ ≤ K * ‖f t‖ + B * M := by
    dsimp only [f']
    rw [dif_pos ht]
    let r := unitInterval.symm ⟨t, ht⟩
    exact (norm_adjoint_apply_sub_le (A r) (A' r) (p₁ r x y) (p₂ r x' y')).trans
      (add_le_add (mul_le_mul_of_nonneg_right (hAm r) (norm_nonneg _))
        (mul_le_mul (hAd r) (hPm r) (norm_nonneg _) hB))
  have h0 : ‖f 0‖ ≤ ‖(z₁ 1 x - y) - (z₂ 1 x' - y')‖ := by
    simp only [f, sub_zero, hp₁.1 x y, hp₂.1 x' y', le_refl]
  have h := unitInterval_norm_le_of_bounded_derivative hf hK (norm_nonneg _)
    (mul_nonneg hB hM) h0 hDer (unitInterval.symm s)
  simpa only [f, unitInterval.coe_symm_eq, sub_sub_cancel] using h



omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- Exact backward adjoint (7) stability for laws represented by two
coupled labels with uniform coordinate discrepancy; also allows the data
pair to change. -/
theorem continuumAdjoint_coupled_stability
    (ξ : Measure Ω) [IsProbabilityMeasure ξ]
    (a b : Ω → ParameterPath Θ) (ha : Measurable a) (hb : Measurable b)
    {φ : Z → Θ → Z} (K : ℝ≥0)
    (hJs : ∀ u, LipschitzWith K (fun x => fderiv ℝ (fun z => φ z u) x))
    (hJt : ∀ x, LipschitzWith K (fun u => fderiv ℝ (fun z => φ z u) x))
    (hJbound : ∀ x u, ‖fderiv ℝ (fun z => φ z u) x‖ ≤ (K : ℝ))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ s : Depth, ∀ᵐ ω ∂ξ, ‖a ω s - b ω s‖ ≤ δ)
    {z₁ z₂ : ℝ → X → Z} {p₁ p₂ : ℝ → X → Z → Z}
    (hp₁ : ContinuumAdjoint φ (ξ.map a) z₁ p₁)
    (hp₂ : ContinuumAdjoint φ (ξ.map b) z₂ p₂)
    (x x' : X) (y y' : Z) {D M : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hz : ∀ s : Depth, ‖z₁ s x - z₂ s x'‖ ≤ D)
    (hp : ∀ s : Depth, ‖p₂ s x' y'‖ ≤ M) (s : Depth) :
    ‖p₁ s x y - p₂ s x' y'‖ ≤
      (D + ‖y - y'‖ + ((K : ℝ) * (D + δ)) * M) * Real.exp (K + 1) := by
  letI : IsProbabilityMeasure (ξ.map a) := Measure.isProbabilityMeasure_map ha.aemeasurable
  have hA (r : Depth) :
      ‖averagedStateJacobian φ (ξ.map a) r (z₁ r x)‖ ≤ (K : ℝ) :=
    continuumJacobian_norm_le φ (ξ.map a) hJbound r _
  have hAd (r : Depth) :
      ‖averagedStateJacobian φ (ξ.map a) r (z₁ r x) -
        averagedStateJacobian φ (ξ.map b) r (z₂ r x')‖ ≤ (K : ℝ) * (D + δ) :=
    (continuumJacobian_coupled_stability ξ a b ha hb φ K hJs hJt hJbound r δ
      (hδ r) _ _).trans (mul_le_mul_of_nonneg_left (add_le_add (hz r) le_rfl) K.coe_nonneg)
  have main := continuumAdjoint_stability hp₁ hp₂ x x' y y' K.coe_nonneg
    (mul_nonneg K.coe_nonneg (add_nonneg hD hδ0)) hM hA hAd hp s
  have hterm : ‖(z₁ 1 x - y) - (z₂ 1 x' - y')‖ ≤ D + ‖y - y'‖ := by
    rw [show z₁ 1 x - y - (z₂ 1 x' - y') = (z₁ 1 x - z₂ 1 x') - (y - y') by abel]
    exact (norm_sub_le _ _).trans (add_le_add (hz ⟨1, zero_le_one, le_rfl⟩) le_rfl)
  exact main.trans (mul_le_mul_of_nonneg_right
    (add_le_add hterm le_rfl) (Real.exp_nonneg _))

end Adjoint


section DataContinuity
variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

private theorem continuous_of_pointwise_norm_sub_bound {D F : Type*} [TopologicalSpace D]
    [NormedAddCommGroup F] {f : D → F}
    (h : ∀ x, ∃ g : D → ℝ, ContinuousAt g x ∧ g x = 0 ∧ ∀ y, ‖f y - f x‖ ≤ g y) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨g, hg, hg0, hgB⟩ := h x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  rw [ContinuousAt, hg0] at hg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
    (fun _ => norm_nonneg _) hgB

omit [CompleteSpace Z] in
/-- At a fixed depth, the exact continuum forward state is continuous in
the input. -/
theorem continuumForward_continuous_data
    (μ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ]
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z} (K : ℝ≥0)
    (hFs : ∀ u, LipschitzWith K (fun x => φ x u))
    (hFt : ∀ x, LipschitzWith K (φ x)) (hFzero : ∀ u, φ 0 u = 0)
    {z : ℝ → X → Z} (hz : ContinuumForward V φ μ z) (s : Depth) :
    Continuous (fun x : X => z s x) := by
  apply continuous_of_pointwise_norm_sub_bound
  intro x
  refine ⟨fun x' => ‖V x' - V x‖ * Real.exp (K + 1), ?_, ?_, ?_⟩
  · exact ((V.continuous.sub continuous_const).norm.mul continuous_const).continuousAt
  · simp
  · intro x'
    have hmap : ContinuumForward V φ (μ.map id) z := by simpa only [Measure.map_id] using hz
    simpa only [mul_zero, add_zero] using
      continuumForward_coupled_stability μ id id measurable_id measurable_id K hFs hFt hFzero
        le_rfl (fun _ => Eventually.of_forall (fun γ => by simp only [sub_self, norm_zero, le_refl]))
        hmap hmap s x' x

/-- Joint continuity in input and output label of the actual adjoint at a
fixed depth. This supplies measurability of the data integrand, without any
pointwise assumptions on the data distribution. -/
theorem continuumAdjoint_continuous_data
    (μ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ]
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z} (K : ℝ≥0)
    (hFs : ∀ u, LipschitzWith K (fun x => φ x u))
    (hFt : ∀ x, LipschitzWith K (φ x)) (hFzero : ∀ u, φ 0 u = 0)
    (hJs : ∀ u, LipschitzWith K (fun x => fderiv ℝ (fun z => φ z u) x))
    (hJt : ∀ x, LipschitzWith K (fun u => fderiv ℝ (fun z => φ z u) x))
    (hJbound : ∀ x u, ‖fderiv ℝ (fun z => φ z u) x‖ ≤ (K : ℝ))
    {z : ℝ → X → Z} {p : ℝ → X → Z → Z}
    (hz : ContinuumForward V φ μ z) (hp : ContinuumAdjoint φ μ z p)
    (hP : ∀ (s : Depth) x y, ‖p s x y‖ ≤ ‖z 1 x - y‖ * Real.exp ((K : ℝ) * (1 - s)))
    (s : Depth) : Continuous (fun xy : X × Z => p s xy.1 xy.2) := by
  apply continuous_of_pointwise_norm_sub_bound
  intro xy
  let M := ‖z 1 xy.1 - xy.2‖ * Real.exp (K : ℝ)
  have hM : 0 ≤ M := mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  let D (uv : X × Z) := ‖V uv.1 - V xy.1‖ * Real.exp (K + 1)
  have hDc : Continuous D :=
    (((V.continuous.comp continuous_fst).sub continuous_const).norm.mul continuous_const)
  refine ⟨fun uv => (D uv + ‖uv.2 - xy.2‖ + (K : ℝ) * D uv * M) *
    Real.exp (K + 1), ?_, ?_, ?_⟩
  · exact (((hDc.add ((continuous_snd.sub continuous_const).norm)).add
      ((continuous_const.mul hDc).mul continuous_const)).mul continuous_const).continuousAt
  · simp [D]
  · intro uv
    have hzMap : ContinuumForward V φ (μ.map id) z := by simpa only [Measure.map_id] using hz
    have hpMap : ContinuumAdjoint φ (μ.map id) z p := by simpa only [Measure.map_id] using hp
    have hDz (r : Depth) : ‖z r uv.1 - z r xy.1‖ ≤ D uv := by
      simpa only [D, mul_zero, add_zero] using
        continuumForward_coupled_stability μ id id measurable_id measurable_id K hFs hFt hFzero
          le_rfl (fun _ => Eventually.of_forall (fun γ => by simp only [sub_self, norm_zero, le_refl]))
          hzMap hzMap r uv.1 xy.1
    have hPm (r : Depth) : ‖p r xy.1 xy.2‖ ≤ M := by
      apply (hP r xy.1 xy.2).trans
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ r.property.1) K.coe_nonneg).trans_eq (mul_one _)
    simpa only [add_zero] using
      continuumAdjoint_coupled_stability μ id id measurable_id measurable_id K hJs hJt hJbound
        le_rfl (fun _ => Eventually.of_forall (fun γ => by simp only [sub_self, norm_zero, le_refl]))
        hpMap hpMap uv.1 xy.1 uv.2 xy.2
        (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) hM hDz hPm s

end DataContinuity


section Coordinate
variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [InnerProductSpace ℝ Θ] [CompleteSpace Θ]

omit [NormedSpace ℝ X] [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] in
/-- The *literal* parameter-gradient integrand is measurable in the data
once the fixed-law forward and backward fields are solved. -/
theorem continuumCoordinateVelocity_integrand_aestronglyMeasurable
    (ρ : Measure (X × Z)) (φ : Z → Θ → Z) (z : ℝ → X → Z) (p : ℝ → X → Z → Z)
    (hJ : ∀ a, Continuous (fun w => fderiv ℝ (φ w) a))
    (s : Depth) (a : Θ)
    (hz : Continuous (fun x : X => z s x))
    (hp : Continuous (fun xy : X × Z => p s xy.1 xy.2)) :
    AEStronglyMeasurable
      (fun xy : X × Z => ContinuousLinearMap.adjoint (fderiv ℝ (φ (z s xy.1)) a)
        (p s xy.1 xy.2)) ρ := by
  exact (((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Θ) (F := Z)).continuous.comp
    ((hJ a).comp (hz.comp continuous_fst))).clm_apply hp).aestronglyMeasurable

/-- Quantitative common-label stability for the *actual* continuum
training velocity. The same initial-label coupling may be used at every
time in a bounded-displacement path-law fixed point. -/
theorem continuumCoordinateVelocity_coupled_stability
    (ρ : Measure (X × Z)) [IsProbabilityMeasure ρ]
    (ξ : Measure Ω) [IsProbabilityMeasure ξ]
    (a b : Ω → ParameterPath Θ) (ha : Measurable a) (hb : Measurable b)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z} (K : ℝ≥0)
    (hFs : ∀ u, LipschitzWith K (fun x => φ x u))
    (hFt : ∀ x, LipschitzWith K (φ x)) (hFzero : ∀ u, φ 0 u = 0)
    (hJs : ∀ u, LipschitzWith K (fun x => fderiv ℝ (fun z => φ z u) x))
    (hJt : ∀ x, LipschitzWith K (fun u => fderiv ℝ (fun z => φ z u) x))
    (hJbound : ∀ x u, ‖fderiv ℝ (fun z => φ z u) x‖ ≤ (K : ℝ))
    (hBs : ∀ u, LipschitzWith K (fun x => fderiv ℝ (φ x) u))
    (hBbound : ∀ x u, ‖fderiv ℝ (φ x) u‖ ≤ (K : ℝ))
    {δ M : ℝ} (hδ0 : 0 ≤ δ) (hM : 0 ≤ M)
    (hδ : ∀ s : Depth, ∀ᵐ ω ∂ξ, ‖a ω s - b ω s‖ ≤ δ)
    {z₁ z₂ : ℝ → X → Z} {p₁ p₂ : ℝ → X → Z → Z}
    (hz₁ : ContinuumForward V φ (ξ.map a) z₁)
    (hz₂ : ContinuumForward V φ (ξ.map b) z₂)
    (hp₁ : ContinuumAdjoint φ (ξ.map a) z₁ p₁)
    (hp₂ : ContinuumAdjoint φ (ξ.map b) z₂ p₂)
    (hP₁ : ∀ (s : Depth) x y, ‖p₁ s x y‖ ≤ ‖z₁ 1 x - y‖ * Real.exp ((K : ℝ) * (1 - s)))
    (hP₂ : ∀ (s : Depth) x y, ‖p₂ s x y‖ ≤ ‖z₂ 1 x - y‖ * Real.exp ((K : ℝ) * (1 - s)))
    (hM₁ : ∀ᵐ xy : X × Z ∂ρ, ∀ s : Depth, ‖p₁ s xy.1 xy.2‖ ≤ M)
    (hM₂ : ∀ᵐ xy : X × Z ∂ρ, ∀ s : Depth, ‖p₂ s xy.1 xy.2‖ ≤ M)
    (s : Depth) (θ : Θ) :
    let Cq := (K : ℝ) * Real.exp (K + 1)
    let Cp := (Cq + (K : ℝ) * (Cq + 1) * M) * Real.exp (K + 1)
    ‖continuumCoordinateVelocity ρ φ z₁ p₁ s θ -
      continuumCoordinateVelocity ρ φ z₂ p₂ s θ‖ ≤ (K : ℝ) * (Cp + Cq * M) * δ := by
  intro Cq Cp
  letI : IsProbabilityMeasure (ξ.map a) := Measure.isProbabilityMeasure_map ha.aemeasurable
  letI : IsProbabilityMeasure (ξ.map b) := Measure.isProbabilityMeasure_map hb.aemeasurable
  have hCq : 0 ≤ Cq := mul_nonneg K.coe_nonneg (Real.exp_nonneg _)
  have hQ (r : Depth) (x : X) : ‖z₁ r x - z₂ r x‖ ≤ Cq * δ := by
    simpa only [sub_self, norm_zero, zero_add, Cq, mul_right_comm _ δ] using
      continuumForward_coupled_stability ξ a b ha hb K hFs hFt hFzero hδ0 hδ hz₁ hz₂ r x x
  have hP (xy : X × Z) (hxy : ∀ r : Depth, ‖p₂ r xy.1 xy.2‖ ≤ M) :
      ‖p₁ s xy.1 xy.2 - p₂ s xy.1 xy.2‖ ≤ Cp * δ := by
    have hb := continuumAdjoint_coupled_stability ξ a b ha hb K hJs hJt hJbound hδ0 hδ
      hp₁ hp₂ xy.1 xy.1 xy.2 xy.2 (mul_nonneg hCq hδ0) hM (fun r => hQ r xy.1) hxy s
    convert hb using 1
    simp only [Cp, sub_self, norm_zero, add_zero]
    ring
  let F₁ (xy : X × Z) := ContinuousLinearMap.adjoint (fderiv ℝ (φ (z₁ s xy.1)) θ) (p₁ s xy.1 xy.2)
  let F₂ (xy : X × Z) := ContinuousLinearMap.adjoint (fderiv ℝ (φ (z₂ s xy.1)) θ) (p₂ s xy.1 xy.2)
  have hI {z : ℝ → X → Z} {p : ℝ → X → Z → Z}
      (hz : Continuous (fun x : X => z s x)) (hp : Continuous (fun xy : X × Z => p s xy.1 xy.2))
      (hP : ∀ᵐ xy : X × Z ∂ρ, ∀ r : Depth, ‖p r xy.1 xy.2‖ ≤ M) :
      Integrable (fun xy : X × Z => ContinuousLinearMap.adjoint (fderiv ℝ (φ (z s xy.1)) θ)
          (p s xy.1 xy.2)) ρ := by
    apply Integrable.of_bound
      (continuumCoordinateVelocity_integrand_aestronglyMeasurable ρ φ z p
        (fun a => (hBs a).continuous) s θ hz hp) ((K : ℝ) * M)
    filter_upwards [hP] with xy hxy
    apply (ContinuousLinearMap.adjoint (fderiv ℝ (φ (z s xy.1)) θ)).le_opNorm _
      |>.trans
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul (hBbound _ _) (hxy s) (norm_nonneg _) K.coe_nonneg
  have hI₁ : Integrable F₁ ρ := hI
    (continuumForward_continuous_data (ξ.map a) K hFs hFt hFzero hz₁ s)
    (continuumAdjoint_continuous_data (ξ.map a) K hFs hFt hFzero hJs hJt hJbound hz₁ hp₁ hP₁ s) hM₁
  have hI₂ : Integrable F₂ ρ := hI
    (continuumForward_continuous_data (ξ.map b) K hFs hFt hFzero hz₂ s)
    (continuumAdjoint_continuous_data (ξ.map b) K hFs hFt hFzero hJs hJt hJbound hz₂ hp₂ hP₂ s) hM₂
  have hFinal : ∀ᵐ xy ∂ρ, ‖F₁ xy - F₂ xy‖ ≤ (K : ℝ) * (Cp + Cq * M) * δ := by
    filter_upwards [hM₂] with xy hxy
    let A := fderiv ℝ (φ (z₁ s xy.1)) θ
    let B := fderiv ℝ (φ (z₂ s xy.1)) θ
    have hAB : ‖A - B‖ ≤ (K : ℝ) * (Cq * δ) :=
      ((hBs θ).norm_sub_le (z₁ s xy.1) (z₂ s xy.1)).trans
        (mul_le_mul_of_nonneg_left (hQ s xy.1) K.coe_nonneg)
    calc
      ‖F₁ xy - F₂ xy‖ ≤ ‖A‖ * ‖p₁ s xy.1 xy.2 - p₂ s xy.1 xy.2‖ +
          ‖A - B‖ * ‖p₂ s xy.1 xy.2‖ := norm_adjoint_apply_sub_le A B _ _
      _ ≤ (K : ℝ) * (Cp * δ) + ((K : ℝ) * (Cq * δ)) * M :=
        add_le_add (mul_le_mul (hBbound _ _) (hP xy hxy) (norm_nonneg _) K.coe_nonneg)
          (mul_le_mul hAB (hxy s) (norm_nonneg _) (mul_nonneg K.coe_nonneg (mul_nonneg hCq hδ0)))
      _ = _ := by ring
  have hS := norm_integral_le_of_norm_le_const (μ := ρ) hFinal
  rw [integral_sub hI₁ hI₂] at hS
  change ‖-(∫ xy, F₁ xy ∂ρ) - -(∫ xy, F₂ xy ∂ρ)‖ ≤ _
  rw [show -(∫ xy, F₁ xy ∂ρ) - -(∫ xy, F₂ xy ∂ρ) =
    -((∫ xy, F₁ xy ∂ρ) - (∫ xy, F₂ xy ∂ρ)) by abel, norm_neg]
  simpa using hS

end Coordinate


section CompactData
variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]

omit [BorelSpace X] [BorelSpace Z] in
/-- A finite compact-support envelope works simultaneously for all the
fixed path laws in a trial family. This removes the pointwise adjoint
envelope hypothesis in the common-label estimate under Assumption 2.2(i). -/
theorem exists_fixedProfile_common_adjoint_envelope
    (ρ : Measure (X × Z)) (hc : IsCompact ρ.support) (V : X →L[ℝ] Z) (K : ℝ≥0) :
    ∃ M : ℝ≥0, ∀ (z : ℝ → X → Z) (p : ℝ → X → Z → Z),
      (∀ (s : Depth) x, ‖z s x‖ ≤ ‖V x‖ * Real.exp ((K : ℝ) * s)) →
      (∀ (s : Depth) x y, ‖p s x y‖ ≤ ‖z 1 x - y‖ * Real.exp ((K : ℝ) * (1 - s))) →
      ∀ᵐ xy : X × Z ∂ρ, ∀ s : Depth, ‖p s xy.1 xy.2‖ ≤ (M : ℝ) := by
  let g (xy : X × Z) := (‖V xy.1‖ * Real.exp (K : ℝ) + ‖xy.2‖) * Real.exp (K : ℝ)
  have hg : Continuous g := (((V.continuous.comp continuous_fst).norm.mul
    continuous_const).add continuous_snd.norm).mul continuous_const
  obtain ⟨B, hB⟩ := hc.bddAbove_image hg.continuousOn
  refine ⟨Real.toNNReal B, ?_⟩
  intro z p hz hp
  filter_upwards [ρ.support_mem_ae] with xy hxy
  intro s
  have hz1 : ‖z 1 xy.1‖ ≤ ‖V xy.1‖ * Real.exp (K : ℝ) := by
    simpa only [mul_one] using hz (⟨1, zero_le_one, le_rfl⟩ : Depth) xy.1
  have hExp : Real.exp ((K : ℝ) * (1 - s)) ≤ Real.exp (K : ℝ) := by
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ s.property.1) K.coe_nonneg).trans_eq (mul_one _)
  calc
    ‖p s xy.1 xy.2‖ ≤ ‖z 1 xy.1 - xy.2‖ * Real.exp ((K : ℝ) * (1 - s)) := hp s _ _
    _ ≤ g xy := mul_le_mul
      ((norm_sub_le _ _).trans (add_le_add hz1 le_rfl)) hExp (Real.exp_nonneg _) (by positivity)
    _ ≤ B := hB ⟨xy, hxy, rfl⟩
    _ ≤ ↑(Real.toNNReal B) := Real.le_coe_toNNReal _

end CompactData

end CompositionalNetwork
