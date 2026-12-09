module

public import CompositionalNetwork.FiniteBounds
public import CompositionalNetwork.LLN.AuxiliaryForward
public import CompositionalNetwork.LLN.AveragedDepth
public import CompositionalNetwork.LLN.SamplingMoments
public import Mathlib.MeasureTheory.Integral.IntegrableOn

@[expose] public section

/-!
# Fixed-time auxiliary LLN from the averaged continuum equation

This supplies the path-to-discrete application of Appendix B.1 once a
deterministic fixed-time continuum state and the actual layer marginal
laws are available. The explicit remaining continuum estimates are
(14), (17), (114) plus the integral formulation of (6). The label
coupling is the actual pushforward law in (12) and (23).
-/

namespace CompositionalNetwork

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

variable {Ω Θ d : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] [Fintype d]
variable [MeasurableSpace (EuclideanSpace ℝ d)] [BorelSpace (EuclideanSpace ℝ d)]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

local notation "Z" => EuclideanSpace ℝ d

/-- Bounded measurable vectors yield both legitimate Bochner moments,
and the sharp coefficient for the raw second moment. -/
private theorem integrable_norm_square_of_norm_le
    {F : Type*} [NormedAddCommGroup F] {X : Ω → F}
    (hX : AEStronglyMeasurable X μ) {R : ℝ}
    (hBound : ∀ ω, ‖X ω‖ ≤ R) :
    Integrable X μ ∧ Integrable (fun ω => ‖X ω‖ ^ 2) μ ∧
      (∫ ω, ‖X ω‖ ^ 2 ∂μ) ≤ R ^ 2 := by
  have hSquare (ω : Ω) : ‖X ω‖ ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hBound ω) 2
  have h2 : Integrable (fun ω => ‖X ω‖ ^ 2) μ := by
    apply Integrable.of_bound (hX.norm.pow 2) (R ^ 2)
    filter_upwards [] with ω
    simpa only [Pi.pow_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖X ω‖)] using hSquare ω
  refine ⟨Integrable.of_bound hX R (Filter.Eventually.of_forall hBound), h2, ?_⟩
  have H := integral_mono_ae h2 (integrable_const (R ^ 2))
    (Filter.Eventually.of_forall hSquare)
  simpa using H

/-- The fixed-time and fixed-input quantitative LLN from the exact
averaged depth equation. All moments and Euler consistency are now
consequences, rather than separate assumptions. The same universal
constant can be used in outer suprema once the continuum bounds C,D,K,M
are uniform in training time and input. -/
theorem auxiliaryForward_secondMoment_le_of_averagedDepth
    (L : ℕ+) {φ : Z → Θ → Z} (hφ : Measurable (Function.uncurry φ))
    {θ : Fin L → Ω → Θ} (hθ : ∀ i, Measurable (θ i)) (hInd : iIndepFun θ μ)
    (ν : ℝ → Measure Θ) (hProb : ∀ s ∈ Icc (0 : ℝ) 1, IsProbabilityMeasure (ν s))
    (hLaw : ∀ i : Fin L, Measure.map (θ i) μ = ν (llnDepthGrid L i.castSucc))
    (a₀ : Θ) (z₀ : Z) (q : ℝ → Z) (hInit : q 0 = z₀)
    {C D K M : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hφzero : ∀ a, φ 0 a = 0)
    (hφdiff : ∀ a, Differentiable ℝ (fun z => φ z a))
    (hφderiv : ∀ z a, ‖fderiv ℝ (fun u => φ u a) z‖ ≤ C)
    (hAdepth : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
      ‖(∫ a, φ x a ∂(ν r)) - (∫ a, φ x a ∂(ν s))‖ ≤ D * |r - s| * ‖x‖)
    (hqLip : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖q r - q s‖ ≤ K * |r - s|)
    (hqBound : ∀ s ∈ Icc (0 : ℝ) 1, ‖q s‖ ≤ M)
    (hODE : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
      q b - q a = ∫ r in a..b, ∫ v, φ (q r) v ∂(ν r))
    (j : Fin (L.val + 1)) :
    (∫ ω, ‖forwardState L φ (fun i => θ i ω) z₀ j - q (llnDepthGrid L j)‖ ^ 2 ∂μ) ≤
      (3 * (C * M) ^ 2 + 4 * (C * K + D * M) ^ 2) * Real.exp (2 * C + 3 * C ^ 2 + 1) /
        (L.val : ℝ) := by
  let ref (j : Fin (L.val + 1)) := q (llnDepthGrid L j)
  let A (s : ℝ) (x : Z) := ∫ a, φ x a ∂(ν s)
  have hBlockMeas (z : Z) : Measurable (φ z) :=
    hφ.comp (measurable_const.prodMk measurable_id)
  have hLip (a : Θ) (x y : Z) : ‖φ x a - φ y a‖ ≤ C * ‖x - y‖ := by
    exact (convex_univ : Convex ℝ (univ : Set Z)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hφdiff a z) (fun z _ => hφderiv z a) (mem_univ y) (mem_univ x)
  have hBlockNorm (x : Z) (a : Θ) : ‖φ x a‖ ≤ C * ‖x‖ :=
    by simpa [hφzero] using hLip a x 0
  have hAstate (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x y : Z) :
      ‖A s x - A s y‖ ≤ C * ‖x - y‖ := by
    letI : IsProbabilityMeasure (ν s) := hProb s hs
    have hInt (z : Z) : Integrable (φ z) (ν s) := Integrable.of_bound
      (hBlockMeas z).aestronglyMeasurable (C * ‖z‖) (Filter.Eventually.of_forall (hBlockNorm z))
    have H := norm_integral_le_of_norm_le_const (μ := ν s) (f := fun a => φ x a - φ y a)
      (Filter.Eventually.of_forall fun a => hLip a x y)
    rw [integral_sub (hInt x) (hInt y)] at H
    simpa [A] using H
  have hMean (i : Fin L) :
      (∫ ω, φ (ref i.castSucc) (θ i ω) ∂μ) =
        A (llnDepthGrid L i.castSucc) (ref i.castSucc) := by
    unfold A
    rw [← hLaw i, integral_map (hθ i).aemeasurable
      (hBlockMeas (ref i.castSucc)).aestronglyMeasurable]
  have hErr (i : Fin (L.val + 1)) :
      Integrable (fun ω => forwardState L φ (fun k => θ k ω) z₀ i - ref i) μ ∧
      Integrable (fun ω => ‖forwardState L φ (fun k => θ k ω) z₀ i - ref i‖ ^ 2) μ := by
    have hMe : Measurable (fun ω => forwardState L φ (fun k => θ k ω) z₀ i - ref i) :=
      (measurable_forwardState_of_layers L hφ hθ z₀ i).sub measurable_const
    have H (ω : Ω) : ‖forwardState L φ (fun k => θ k ω) z₀ i - ref i‖ ≤
        Real.exp C * ‖z₀‖ + M :=
      (norm_sub_le _ _).trans (add_le_add
        (norm_forwardState_le_exp φ hC hφzero hφdiff hφderiv L (fun k => θ k ω) z₀ i)
        (hqBound _ (llnDepthGrid_mem_unitInterval L i)))
    have h := integrable_norm_square_of_norm_le (μ := μ) hMe.aestronglyMeasurable H
    exact ⟨h.1, h.2.1⟩
  have hSample (i : Fin L) :=
    integrable_norm_square_of_norm_le (μ := μ)
      ((hBlockMeas (ref i.castSucc)).comp (hθ i)).aestronglyMeasurable
      (fun ω => (hBlockNorm (ref i.castSucc) (θ i ω)).trans
        (mul_le_mul_of_nonneg_left (hqBound _ (llnDepthGrid_mem_unitInterval L i.castSucc)) hC))
  have hNoise (i : Fin L) :=
    integral_norm_scaled_sub_mean_sq_le (hSample i).1 (hSample i).2.1 ((L.val : ℝ)⁻¹)
  have Bnon : 0 ≤ C * K + D * M := by positivity
  have hDft (i : Fin L) :
      ‖(L.val : ℝ)⁻¹ • (∫ w, φ (ref i.castSucc) (θ i w) ∂μ) - (ref i.succ - ref i.castSucc)‖ ≤
        (C * K + D * M) * ((L.val : ℝ)⁻¹) ^ 2 := by
    rw [hMean i]
    exact norm_averagedDepthEuler_defect_le L A q Bnon
      (fun _ hr _ hs => norm_averagedDepthIntegrand_sub_le A q hC hD hAstate hAdepth hqLip hqBound hr hs)
      (fun i => hODE _ (llnDepthGrid_mem_unitInterval L i.castSucc)
        _ (llnDepthGrid_mem_unitInterval L i.succ) (llnDepthGrid_castSucc_le_succ L i)) i
  apply auxiliaryForward_secondMoment_le_of_localBounds L hφ hθ hInd a₀ z₀ ref
    (by simpa [ref] using hInit) hC Bnon (sq_nonneg _) hLip
    (fun i => (hErr i).1) (fun i => (hErr i).2) (fun i => (hSample i).1)
    (fun i => (hNoise i).1) ?_ hDft j
  intro i
  exact (hNoise i).2.trans (by
    rw [mul_comm ((L.val : ℝ)⁻¹ ^ 2)]
    exact mul_le_mul_of_nonneg_right (hSample i).2.2 (sq_nonneg _))

end CompositionalNetwork
