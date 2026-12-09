module

public import CompositionalNetwork.ProfileStability
public import CompositionalNetwork.ContinuumRegularity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # Time regularity of the exact continuum profiles
The one-depth transport bound uses the explicit coupling of two times
given by the same original path. State and adjoint comparisons use those
coupled time marginals, not a new transition kernel on parameter space.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace CompositionalNetwork

variable {Ω Θ : Type*} [MeasurableSpace Ω] [NormedAddCommGroup Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

/-- Measures on the product whose marginals are the designated two laws. -/
def DepthLawCoupling (μ ν : Measure Θ) :=
  {π : Measure (Θ × Θ) // π.map Prod.fst = μ ∧ π.map Prod.snd = ν}

/-- The squared Wasserstein cost, in extended nonnegative reals.
We keep the infimum of squared costs to avoid requiring any metric
infrastructure or chosen optimal plan. -/
noncomputable def depthTransportCostSquared (μ ν : Measure Θ) : ℝ≥0∞ :=
  ⨅ π : DepthLawCoupling μ ν,
    ∫⁻ ab : Θ × Θ, ENNReal.ofReal (‖ab.1 - ab.2‖ ^ 2) ∂π.val

/-- The explicit shared-label coupling at one depth and its true squared cost. -/
theorem exists_depthLawCoupling_of_sameLabel
    (ξ : Measure Ω) [IsProbabilityMeasure ξ]
    (a b : Ω → ParameterPath Θ) (ha : Measurable a) (hb : Measurable b)
    (s : Depth) (δ : ℝ)
    (hδ : ∀ᵐ ω ∂ξ, ‖a ω s - b ω s‖ ≤ δ) :
    ∃ π : DepthLawCoupling (depthMarginal (ξ.map a) s) (depthMarginal (ξ.map b) s),
      IsProbabilityMeasure π.val ∧
      (∫⁻ ab : Θ × Θ, ENNReal.ofReal (‖ab.1 - ab.2‖ ^ 2) ∂π.val) ≤ ENNReal.ofReal (δ ^ 2) := by
  let R (ω : Ω) := (a ω s, b ω s)
  have hR : Measurable R := ((measurable_depthEval s).comp ha).prodMk ((measurable_depthEval s).comp hb)
  have h₁ : (ξ.map R).map Prod.fst = depthMarginal (ξ.map a) s := by
    rw [Measure.map_map measurable_fst hR, depthMarginal_map ξ ha s]
    rfl
  have h₂ : (ξ.map R).map Prod.snd = depthMarginal (ξ.map b) s := by
    rw [Measure.map_map measurable_snd hR, depthMarginal_map ξ hb s]
    rfl
  refine ⟨⟨ξ.map R, h₁, h₂⟩, Measure.isProbabilityMeasure_map hR.aemeasurable, ?_⟩
  have hcost : Measurable (fun ab : Θ × Θ => ENNReal.ofReal (‖ab.1 - ab.2‖ ^ 2)) :=
    (ENNReal.continuous_ofReal.comp ((continuous_fst.sub continuous_snd).norm.pow 2)).measurable
  change (∫⁻ ab, ENNReal.ofReal (‖ab.1 - ab.2‖ ^ 2) ∂ξ.map R) ≤ _
  rw [lintegral_map hcost hR]
  have hbound : ∀ᵐ ω ∂ξ, ENNReal.ofReal (‖a ω s - b ω s‖ ^ 2) ≤ ENNReal.ofReal (δ ^ 2) := by
    filter_upwards [hδ] with ω hw
    apply ENNReal.ofReal_le_ofReal
    exact pow_le_pow_left₀ (norm_nonneg _) hw 2
  simpa only [lintegral_const, measure_univ, mul_one] using lintegral_mono_ae hbound

/-- The squared-cost version of (21) for the actual law of paths
`μ(t) = Ψ(t, ·)♯ξ`. The pointwise time displacement is sufficient. -/
theorem depthTransportCostSquared_time_le
    (ξ : Measure Ω) [IsProbabilityMeasure ξ]
    (Ψ : ℝ → Ω → ParameterPath Θ) (μ : ℝ → Measure (ParameterPath Θ))
    {T B : ℝ}
    (hΨ : ∀ t ∈ Icc 0 T, Measurable (Ψ t))
    (hμ : ∀ t ∈ Icc 0 T, μ t = ξ.map (Ψ t))
    (hΨtime : ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T,
      ∀ᵐ ω ∂ξ, ‖Ψ t ω - Ψ t' ω‖ ≤ B * |t - t'|)
    {t t' : ℝ} (ht : t ∈ Icc 0 T) (ht' : t' ∈ Icc 0 T) (s : Depth) :
    depthTransportCostSquared (depthMarginal (μ t) s) (depthMarginal (μ t') s) ≤
      ENNReal.ofReal ((B * |t - t'|) ^ 2) := by
  rw [hμ t ht, hμ t' ht']
  obtain ⟨π, _, hπ⟩ := exists_depthLawCoupling_of_sameLabel ξ (Ψ t) (Ψ t')
    (hΨ t ht) (hΨ t' ht') s _
    (by filter_upwards [hΨtime t ht t' ht'] with ω hω
        exact (ContinuousMap.norm_coe_le_norm (Ψ t ω - Ψ t' ω) s).trans hω)
  exact (iInf_le _ π).trans hπ

omit [MeasurableSpace Ω] [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] in
/-- Bounded speed in the path norm gives the time displacement premise
directly from the genuine characteristic derivative. -/
theorem path_time_displacement_le [NormedSpace ℝ Θ]
    (Ψ : ℝ → Ω → ParameterPath Θ) (U : ℝ → Ω → ParameterPath Θ)
    {T B : ℝ}
    (hDer : ∀ t ∈ Icc 0 T, ∀ ω, HasDerivWithinAt (fun r => Ψ r ω) (U t ω) (Icc 0 T) t)
    (hU : ∀ t ∈ Icc 0 T, ∀ ω, ‖U t ω‖ ≤ B)
    {t t' : ℝ} (ht : t ∈ Icc 0 T) (ht' : t' ∈ Icc 0 T) (ω : Ω) :
    ‖Ψ t ω - Ψ t' ω‖ ≤ B * |t - t'| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => hDer r hr ω) (fun r hr => hU r hr ω) ht' ht


section ActualProfiles

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedSpace ℝ Θ]

/-- The two uniform time estimates of (22) for the exact state and adjoint.
If the terminal-residual estimate bounds all adjoints by M on a specified
data set, one constant works on that set for all times and depths.
The state estimate is uniform even without restricting the inputs. -/
theorem continuumProfiles_time_le
    (ξ : Measure Ω) [IsProbabilityMeasure ξ]
    (Ψ : ℝ → Ω → ParameterPath Θ) (μ : ℝ → Measure (ParameterPath Θ))
    {T B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hΨ : ∀ t ∈ Icc 0 T, Measurable (Ψ t))
    (hμ : ∀ t ∈ Icc 0 T, μ t = ξ.map (Ψ t))
    (hΨtime : ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T,
      ∀ᵐ ω ∂ξ, ‖Ψ t ω - Ψ t' ω‖ ≤ B * |t - t'|)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z} {K : ℝ≥0}
    (h : ContinuumResidualRegularity φ K)
    (z : ℝ → ℝ → X → Z) (p : ℝ → ℝ → X → Z → Z)
    (hz : ∀ t ∈ Icc 0 T, ContinuumForward V φ (μ t) (z t))
    (hp : ∀ t ∈ Icc 0 T, ContinuumAdjoint φ (μ t) (z t) (p t))
    (D : Set (X × Z))
    (hP : ∀ t ∈ Icc 0 T, ∀ (xy : X × Z), xy ∈ D → ∀ r : Depth, ‖p t r xy.1 xy.2‖ ≤ M)
    {t t' : ℝ} (ht : t ∈ Icc 0 T) (ht' : t' ∈ Icc 0 T) :
    let Cq := (K : ℝ) * Real.exp (K + 1)
    let Cp := (Cq + (K : ℝ) * (Cq + 1) * M) * Real.exp (K + 1)
    (∀ s : Depth, ∀ x, ‖z t s x - z t' s x‖ ≤ (Cq * B) * |t - t'|) ∧
    (∀ s : Depth, ∀ (xy : X × Z), xy ∈ D →
      ‖p t s xy.1 xy.2 - p t' s xy.1 xy.2‖ ≤ (Cp * B) * |t - t'|) := by
  intro Cq Cp
  let δ := B * |t - t'|
  have hδ0 : 0 ≤ δ := mul_nonneg hB (abs_nonneg _)
  have hδ (s : Depth) : ∀ᵐ ω ∂ξ, ‖Ψ t ω s - Ψ t' ω s‖ ≤ δ := by
    filter_upwards [hΨtime t ht t' ht'] with ω hω
    exact (ContinuousMap.norm_coe_le_norm (Ψ t ω - Ψ t' ω) s).trans hω
  have hZ₁ : ContinuumForward V φ (ξ.map (Ψ t)) (z t) := (hμ t ht) ▸ hz t ht
  have hZ₂ : ContinuumForward V φ (ξ.map (Ψ t')) (z t') := (hμ t' ht') ▸ hz t' ht'
  have hP₁ : ContinuumAdjoint φ (ξ.map (Ψ t)) (z t) (p t) := (hμ t ht) ▸ hp t ht
  have hP₂ : ContinuumAdjoint φ (ξ.map (Ψ t')) (z t') (p t') := (hμ t' ht') ▸ hp t' ht'
  have hCq : 0 ≤ Cq := mul_nonneg K.coe_nonneg (Real.exp_nonneg _)
  have hQ (s : Depth) (x : X) : ‖z t s x - z t' s x‖ ≤ Cq * δ := by
    simpa only [Cq, sub_self, norm_zero, zero_add, mul_right_comm _ δ] using
      continuumForward_coupled_stability ξ (Ψ t) (Ψ t') (hΨ t ht) (hΨ t' ht') K
        h.state_lipschitz h.parameter_lipschitz h.zero hδ0 hδ hZ₁ hZ₂ s x x
  refine ⟨fun s x => by simpa only [δ, mul_assoc] using hQ s x, ?_⟩
  intro s xy hxy
  have hMain := continuumAdjoint_coupled_stability ξ (Ψ t) (Ψ t')
    (hΨ t ht) (hΨ t' ht') K h.statePartial_state_lipschitz h.statePartial_parameter_lipschitz
    h.state_bound hδ0 hδ hP₁ hP₂ xy.1 xy.1 xy.2 xy.2 (mul_nonneg hCq hδ0) hM
      (fun r => hQ r xy.1) (hP t' ht' xy hxy) s
  convert hMain using 1
  simp only [Cp, sub_self, norm_zero, add_zero, δ]
  ring

end ActualProfiles


/-- The actual squared transport bound is finite, and after taking its
square root yields exactly the real-time rate in (21). -/
theorem depthTransportCost_time_le
    (ξ : Measure Ω) [IsProbabilityMeasure ξ]
    (Ψ : ℝ → Ω → ParameterPath Θ) (μ : ℝ → Measure (ParameterPath Θ))
    {T B : ℝ} (hB : 0 ≤ B)
    (hΨ : ∀ t ∈ Icc 0 T, Measurable (Ψ t))
    (hμ : ∀ t ∈ Icc 0 T, μ t = ξ.map (Ψ t))
    (hΨtime : ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T,
      ∀ᵐ ω ∂ξ, ‖Ψ t ω - Ψ t' ω‖ ≤ B * |t - t'|)
    {t t' : ℝ} (ht : t ∈ Icc 0 T) (ht' : t' ∈ Icc 0 T) (s : Depth) :
    let C := depthTransportCostSquared (depthMarginal (μ t) s) (depthMarginal (μ t') s)
    C < ⊤ ∧ Real.sqrt C.toReal ≤ B * |t - t'| := by
  intro C
  have hC : C ≤ ENNReal.ofReal ((B * |t - t'|) ^ 2) :=
    depthTransportCostSquared_time_le ξ Ψ μ hΨ hμ hΨtime ht ht' s
  refine ⟨hC.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  have hr := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hC
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at hr
  exact (Real.sqrt_le_sqrt hr).trans_eq (Real.sqrt_sq (mul_nonneg hB (abs_nonneg _)))

/-- Upgrade an almost-everywhere norm bound of a continuous data profile
to the compact-support scope appearing in Proposition 2.5. -/
theorem norm_le_on_support_of_ae
    {D F : Type*} [TopologicalSpace D] [MeasurableSpace D]
    [NormedAddCommGroup F]
    (ρ : Measure D) {f : D → F} {M : ℝ} (hf : Continuous f)
    (hM : ∀ᵐ x ∂ρ, ‖f x‖ ≤ M) :
    ∀ x ∈ ρ.support, ‖f x‖ ≤ M :=
  fun _ hx => ρ.support_subset_of_isClosed (isClosed_le hf.norm continuous_const) hM hx

end CompositionalNetwork
