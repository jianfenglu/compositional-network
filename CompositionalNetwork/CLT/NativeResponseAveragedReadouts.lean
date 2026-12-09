import CompositionalNetwork.CLT.Proposition43
import CompositionalNetwork.CLT.SamePathResponseReadout
import CompositionalNetwork.CLT.InitialDepthWindowDisintegration

/-! The solved physical C/D rows averaged under the genuine initial labels,
with exact real-depth primitive identities and same-path Lipschitz estimates. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter
open scoped ENNReal NNReal Interval

variable {Θ E : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One proof for both (254) and (257e), retaining the actual original path law (11). -/
theorem averagedNativeParameterReadout_depthLipschitz
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀] (hMom : InitialPathMoment μ₀)
    (K : Depth × Θ → Θ →L[ℝ] E) (q : Depth × Θ → Θ)
    (BK LK : ℝ≥0) (BQ Ls La : ℝ) (hBQ : 0 ≤ BQ) (hLs : 0 ≤ Ls) (hLa : 0 ≤ La)
    (hK : ∀ x, ‖K x‖ ≤ (BK : ℝ)) (hKL : LipschitzWith LK K)
    (hq : ∀ x, ‖q x‖ ≤ BQ) (hqC : Continuous q)
    (hqd : ∀ (r s : Depth) (a b : Θ),
      ‖q (s,b)-q (r,a)‖ ≤ Ls*|(r : ℝ)-(s : ℝ)|+La*dist a b) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      (∀ (r s : Depth),
        ‖(∫ a, K (s,a) (q (s,a)) ∂depthMarginal μ₀ s) -
          (∫ a, K (r,a) (q (r,a)) ∂depthMarginal μ₀ r)‖ ≤
        ((BK : ℝ)*Ls+BQ*(LK : ℝ)+((BK : ℝ)*La+BQ*(LK : ℝ))*Real.sqrt C₀)*
          |(r : ℝ)-(s : ℝ)|) ∧
      Continuous (fun s => ∫ a, K (s,a) (q (s,a)) ∂depthMarginal μ₀ s) := by
  obtain ⟨C₀,hC₀,hInc⟩ := hMom.increments
  let G : Depth → E := fun s => ∫ a, K (s,a) (q (s,a)) ∂depthMarginal μ₀ s
  let B : ℝ := (BK : ℝ)*Ls+BQ*(LK : ℝ)+((BK : ℝ)*La+BQ*(LK : ℝ))*Real.sqrt C₀
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hf : StronglyMeasurable (fun x => K x (q x)) :=
    (hKL.continuous.clm_apply hqC).stronglyMeasurable
  have hKd (r s : Depth) (a b : Θ) :
      ‖K (s,b)-K (r,a)‖ ≤ (LK : ℝ)*(|(r : ℝ)-(s : ℝ)|+dist a b) := by
    have h := hKL.dist_le_mul (s,b) (r,a)
    rw [dist_eq_norm (K (s,b)) (K (r,a))] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ LK.coe_nonneg)
    change max (dist s r) (dist b a) ≤ _
    have hs : dist s r = |(s : ℝ)-(r : ℝ)| := Real.dist_eq (s : ℝ) (r : ℝ)
    rw [hs, abs_sub_comm (s : ℝ) (r : ℝ), dist_comm b a]
    exact max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left (abs_nonneg _))
  have hG (r s : Depth) : ‖G s-G r‖ ≤ B*|(r : ℝ)-(s : ℝ)| :=
    samePathResponseReadout_depthDifference μ₀ K q hf BK.coe_nonneg hBQ LK.coe_nonneg hLa hC₀
      hK hq hKd hqd r s (hInc r s)
  refine ⟨C₀,hC₀,hG,?_⟩
  apply (show LipschitzWith (⟨B,hB⟩ : ℝ≥0) G from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro r s
  rw [dist_eq_norm (G r) (G s)]
  change _ ≤ B * |(r : ℝ)-(s : ℝ)|
  simpa only [norm_sub_rev] using hG r s

/-- Exact bridge from a canonical bounded readout to a real-depth C/D
primitive. Boundedness controls genuine integrability, not only a numerical
Bochner expression that could be zero by convention. -/
theorem averagedNativeParameterReadout_exactPrimitive
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (K : Depth × Θ → Θ →L[ℝ] E) (q : Depth × Θ → Θ)
    (BK BQ : ℝ) (hBK : 0 ≤ BK)
    (hK : ∀ x, ‖K x‖ ≤ BK) (hq : ∀ x, ‖q x‖ ≤ BQ)
    (hcK : Continuous K) (hcq : Continuous q)
    (hcG : Continuous (fun s => ∫ a, K (s,a) (q (s,a)) ∂depthMarginal μ₀ s))
    (u : InitialParameterHilbert μ₀) (hu : u =ᵐ[initialDepthLabelLaw μ₀] q)
    (s t : Depth) (hst : s ≤ t) :
    (∫ x in nativeDepthWindow (Θ := Θ) s t, K x (u x) ∂initialDepthLabelLaw μ₀) =
      ∫ d in (s : ℝ)..(t : ℝ), ∫ a,
        K (continuumTimeClamp zero_le_one d,a) (q (continuumTimeClamp zero_le_one d,a))
          ∂depthMarginal μ₀ (continuumTimeClamp zero_le_one d) := by
  let f (x : Depth × Θ) := K x (q x)
  have hfc : Continuous f := hcK.clm_apply hcq
  have hfi : Integrable f (initialDepthLabelLaw μ₀) :=
    Integrable.of_bound hfc.aestronglyMeasurable (BK*BQ) (ae_of_all _ fun x =>
      ((K x).le_opNorm _).trans (mul_le_mul (hK x) (hq x) (norm_nonneg _) hBK))
  refine (integral_congr_ae ?_).trans
    (integral_initialDepthLabelWindow μ₀ f hfc.stronglyMeasurable hfi hcG.stronglyMeasurable s t hst)
  filter_upwards [hu.filter_mono (ae_mono Measure.restrict_le_self)] with x hx
  exact congrArg (K x) hx

end CompositionalNetwork.CLT
