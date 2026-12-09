module

public import CompositionalNetwork.TrainingVelocity
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Local Lipschitz regularity of finite training

Remark 2.4 of the pinned manuscript. A jointly twice continuously
differentiable block makes the one-sample layer gradients jointly continuously
differentiable. Integrating these over compact data support preserves local
Lipschitz regularity in the complete vector of layer parameters.
-/

@[expose] public section

open MeasureTheory InnerProductSpace Filter
open scoped Topology NNReal

namespace CompositionalNetwork

private theorem integrable_slice_of_compact_support
    {P D E : Type*} [TopologicalSpace P] [TopologicalSpace D] [T2Space D]
    [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : Measure D) [IsFiniteMeasure ρ] (hc : IsCompact ρ.support)
    {F : P × D → E} (hF : Continuous F) (p : P) :
    Integrable (fun d => F (p, d)) ρ := by
  have hF₀ := hF.comp
    (continuous_const.prodMk continuous_id : Continuous (fun d : D => (p, d)))
  have hi := hF₀.continuousOn.integrableOn_compact (μ := ρ) hc
  change Integrable _ (ρ.restrict ρ.support) at hi
  rw [Measure.restrict_eq_self_of_ae_mem (s := ρ.support) ρ.support_mem_ae] at hi
  exact hi

/-- Bound the derivative on a compact parameter neighborhood times the data
support, and integrate the pointwise mean-value estimate. -/
private theorem exists_lipschitzOnWith_integral_closedBall
    {P D E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ρ : Measure D) [IsProbabilityMeasure ρ] (hc : IsCompact ρ.support)
    {F : P × D → E} (hF : ContDiff ℝ 1 F) (p₀ : P) (r : ℝ) :
    ∃ C : ℝ≥0, LipschitzOnWith C (fun p => ∫ d, F (p, d) ∂ρ)
      (Metric.closedBall p₀ r) := by
  let A (p : P) (d : D) := fderiv ℝ (fun b => F (b, d)) p
  have hA : Continuous (Function.uncurry A) := by
    have hs : ContDiff ℝ 1 (Function.uncurry (fun (pd : P × D) (b : P) =>
        F (b, pd.2))) :=
      hF.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    exact (hs.fderiv (n := 0) (g := Prod.fst) contDiff_fst (by decide)).continuous
  obtain ⟨B, hB⟩ := ((isCompact_closedBall p₀ r).prod hc).bddAbove_image hA.norm.continuousOn
  let C : ℝ≥0 := Real.toNNReal B
  refine ⟨C, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro p hp q hq
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub
    (integrable_slice_of_compact_support ρ hc hF.continuous p)
    (integrable_slice_of_compact_support ρ hc hF.continuous q)]
  have hpoint : ∀ᵐ d ∂ρ, ‖F (p, d) - F (q, d)‖ ≤ (C : ℝ) * ‖p - q‖ := by
    filter_upwards [ρ.support_mem_ae] with d hd
    apply Convex.norm_image_sub_le_of_norm_fderiv_le
      (s := Metric.closedBall p₀ r) (𝕜 := ℝ) (f := fun x => F (x, d))
      (fun x _ => (hF.differentiable_one.comp
        (differentiable_id.prodMk (differentiable_const (c := d)))) x)
      ?_ (convex_closedBall p₀ r) hq hp
    intro x hx
    exact (hB ⟨(x, d), ⟨hx, hd⟩, rfl⟩).trans (Real.le_coe_toNNReal B)
  simpa using (norm_integral_le_of_norm_le_const hpoint)

variable {X Z Θ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] [ProperSpace Θ]

variable (ρ : Measure (X × Z)) [IsProbabilityMeasure ρ] (hc : IsCompact ρ.support)
  (L : ℕ+) (V : X →L[ℝ] Z) (φ : Z → Θ → Z)

/-- The whole depth-rescaled finite vector field (5) is Lipschitz on each closed
parameter ball, as used in Remark 2.4. The constant may depend on the ball. -/
theorem exists_lipschitzOnWith_layerVelocity_closedBall
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (θ₀ : Fin L → Θ) (r : ℝ) :
    ∃ C : ℝ≥0, LipschitzOnWith C (layerVelocity ρ hc L V φ (hφ.of_le (by decide)))
      (Metric.closedBall θ₀ r) := by
  let P := Fin L → Θ
  let D := X × Z
  let F (j : Fin L) (w : (P × D) × Θ) : ℝ :=
    dataLoss L V φ (Function.update w.1.1 j w.2) w.1.2
  have hF (j : Fin L) : ContDiff ℝ 2 (F j) := by
    have hu (k : Fin L) : ContDiff ℝ 2
        (fun w : (P × D) × Θ => Function.update w.1.1 j w.2 k) := by
      by_cases hk : k = j
      · subst k
        simpa only [Function.update_self] using
          (contDiff_snd : ContDiff ℝ 2 (Prod.snd : (P × D) × Θ → Θ))
      · simpa only [Function.update_of_ne hk] using
          ((contDiff_apply ℝ Θ k).comp (contDiff_fst.comp contDiff_fst) :
            ContDiff ℝ 2 (fun w : (P × D) × Θ => w.1.1 k))
    have hz := contDiff_forwardState L hφ
      (V.contDiff.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)))
      hu (Fin.last L)
    exact ((hz.sub (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).norm_sq ℝ).div_const 2
  let G (w : P × D) : P := fun j =>
    -(L.val : ℝ) • (toDual ℝ Θ).symm
      (fderiv ℝ (fun a => F j (w, a)) (w.1 j))
  have hG : ContDiff ℝ 1 G := by
    apply contDiff_pi.2
    intro j
    exact (((toDual ℝ Θ).symm.toContinuousLinearEquiv.contDiff).comp
      ((hF j).fderiv (n := 1) (g := fun w : P × D => w.1 j)
        ((contDiff_apply ℝ Θ j).comp contDiff_fst) (by decide))).const_smul _
  have hInt := exists_lipschitzOnWith_integral_closedBall ρ hc hG θ₀ r
  have hEq : layerVelocity ρ hc L V φ (hφ.of_le (by decide)) =
      fun θ : P => ∫ xy : D, G (θ, xy) ∂ρ := by
    funext θ j
    let proj : P →L[ℝ] Θ := ContinuousLinearMap.proj j
    have hproj := proj.integral_comp_comm
      (integrable_slice_of_compact_support ρ hc hG.continuous θ)
    change (∫ xy : D, G (θ, xy) j ∂ρ) = (∫ xy : D, G (θ, xy) ∂ρ) j at hproj
    rw [← hproj, layerVelocity_eq_neg_integral, ← integral_neg]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro xy
    let h₁ : ContDiff ℝ 1 (Function.uncurry φ) := hφ.of_le (by decide)
    have hs := hasGradientAt_layerSampleLoss L φ h₁ θ (V xy.1) xy.2 j
    let g := ContinuousLinearMap.adjoint
      (fderiv ℝ (φ (forwardState L φ θ (V xy.1) j.castSucc)) (θ j))
      (networkAdjoint L φ (fun a => h₁.differentiable_one.comp
        (differentiable_id.prodMk (differentiable_const (c := a)))) θ (V xy.1) xy.2 j.succ)
    have hd : fderiv ℝ (fun a => F j ((θ, xy), a)) (θ j) =
        (toDual ℝ Θ) ((L.val : ℝ)⁻¹ • g) := hs.hasFDerivAt.fderiv
    change -g = -(L.val : ℝ) • (toDual ℝ Θ).symm
      (fderiv ℝ (fun a => F j ((θ, xy), a)) (θ j))
    have hL : (L.val : ℝ) ≠ 0 := by exact_mod_cast L.property.ne'
    rw [hd, LinearIsometryEquiv.symm_apply_apply, smul_smul, neg_mul, mul_inv_cancel₀ hL,
      neg_one_smul]
  rw [hEq]
  exact hInt

/-- Local Lipschitz regularity of (5) at every finite training parameter vector. -/
theorem locallyLipschitz_layerVelocity (hφ : ContDiff ℝ 2 (Function.uncurry φ)) :
    LocallyLipschitz (layerVelocity ρ hc L V φ (hφ.of_le (by decide))) := by
  intro θ₀
  obtain ⟨C, hC⟩ := exists_lipschitzOnWith_layerVelocity_closedBall ρ hc L V φ hφ θ₀ 1
  exact ⟨C, Metric.closedBall θ₀ 1, Metric.closedBall_mem_nhds θ₀ (by norm_num), hC⟩

end CompositionalNetwork
