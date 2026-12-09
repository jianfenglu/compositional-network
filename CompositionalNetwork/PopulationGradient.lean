module

public import CompositionalNetwork.Backprop
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The population layer gradient, Section 2.1, equation (4) -/

public section
open MeasureTheory InnerProductSpace Filter
open scoped Topology

namespace CompositionalNetwork

/-- On a compact data support the jointly continuous partial derivative is bounded
uniformly on a closed parameter ball, which justifies differentiation under the integral. -/
private theorem hasGradientAt_integral_of_compact_support
    {D P : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P] [ProperSpace P]
    (ρ : Measure D) [IsFiniteMeasure ρ] (hc : IsCompact ρ.support)
    (F : P × D → ℝ) (hF : ContDiff ℝ 1 F) (a : P) (G : D → P)
    (hG : ∀ d, HasGradientAt (fun b => F (b, d)) (G d) a) :
    HasGradientAt (fun b => ∫ d, F (b, d) ∂ρ) (∫ d, G d ∂ρ) a := by
  let A (b : P) (d : D) := fderiv ℝ (fun p => F (p, d)) b
  have hA : Continuous (Function.uncurry A) := by
    have hs : ContDiff ℝ 1 (Function.uncurry (fun (bd : P × D) (p : P) => F (p, bd.2))) :=
      hF.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    exact (hs.fderiv (n := 0) (g := Prod.fst) contDiff_fst (by decide)).continuous
  obtain ⟨B, hB⟩ := ((isCompact_closedBall a 1).prod hc).bddAbove_image hA.norm.continuousOn
  have hd (b : P) (d : D) : HasFDerivAt (fun p => F (p, d)) (A b d) b :=
    (hF.differentiable_one.comp (differentiable_id.prodMk (differentiable_const (c := d))) b).hasFDerivAt
  have hcont (b : P) : Continuous (fun d => F (b, d)) := hF.continuous.comp
    (continuous_const.prodMk continuous_id)
  have hint := (hcont a).continuousOn.integrableOn_compact (μ := ρ) hc
  change Integrable _ (ρ.restrict ρ.support) at hint
  rw [Measure.restrict_eq_self_of_ae_mem (s := ρ.support) ρ.support_mem_ae] at hint
  have hsupp : ∀ᵐ d ∂ρ, d ∈ ρ.support := ρ.support_mem_ae
  have hmeas : AEStronglyMeasurable (A a) ρ :=
    (hA.comp (continuous_const.prodMk continuous_id : Continuous (fun d : D => (a, d)))).aestronglyMeasurable
  have hbound : ∀ᵐ d ∂ρ, ∀ b ∈ Metric.closedBall a 1, ‖A b d‖ ≤ B := by
    filter_upwards [hsupp] with d hds
    intro b hb
    exact hB ⟨(b, d), ⟨hb, hds⟩, rfl⟩
  have hdiff : HasFDerivAt (fun b => ∫ d, F (b, d) ∂ρ) (∫ d, A a d ∂ρ) a :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun b d => F (b, d))
      (F' := A) (bound := fun _ => B) (Metric.closedBall_mem_nhds a (by norm_num : 0 < (1 : ℝ)))
      (Eventually.of_forall fun b => (hcont b).aestronglyMeasurable) hint hmeas hbound
      (integrable_const _) (Eventually.of_forall fun d b _ => hd b d)
  have hGcont : Continuous G := by
    have hAG : G = fun d => (toDual ℝ P).symm (A a d) := by
      funext d
      rw [show A a d = (toDual ℝ P) (G d) from (hG d).hasFDerivAt.fderiv]
      simp
    rw [hAG]
    exact (toDual ℝ P).symm.continuous.comp
      (hA.comp (continuous_const.prodMk continuous_id : Continuous (fun d : D => (a, d))))
  have hGint := hGcont.continuousOn.integrableOn_compact (μ := ρ) hc
  change Integrable G (ρ.restrict ρ.support) at hGint
  rw [Measure.restrict_eq_self_of_ae_mem (s := ρ.support) hsupp] at hGint
  apply hasGradientAt_iff_hasFDerivAt.mpr
  apply hdiff.congr_fderiv
  change (∫ d, A a d ∂ρ) = (toDual ℝ P) (∫ d, G d ∂ρ)
  calc
    _ = ∫ d, (toDual ℝ P) (G d) ∂ρ :=
      integral_congr_ae (Eventually.of_forall fun d => (hG d).hasFDerivAt.fderiv)
    _ = _ := (toDual ℝ P).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hGint

variable {X Z Θ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] [ProperSpace Θ]

/-- Equation (4). The derivative is taken in just one layer of the data-integrated loss. -/
theorem hasGradientAt_layerPopulationLoss (ρ : Measure (X × Z)) [IsProbabilityMeasure ρ]
    (hc : IsCompact ρ.support) (L : ℕ+) (V : X →L[ℝ] Z) (φ : Z → Θ → Z)
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (θ : Fin L → Θ) (j : Fin L) :
    let hdZ := fun a => hφ.differentiable_one.comp (differentiable_id.prodMk (differentiable_const (c := a)))
    HasGradientAt (fun a => populationLoss ρ hc L V φ (fun b => (hdZ b).continuous)
      (Function.update θ j a))
      ((L.val : ℝ)⁻¹ • ∫ xy : X × Z, ContinuousLinearMap.adjoint
        (fderiv ℝ (φ (forwardState L φ θ (V xy.1) j.castSucc)) (θ j))
        (networkAdjoint L φ hdZ θ (V xy.1) xy.2 j.succ) ∂ρ) (θ j) := by
  dsimp only
  let F (p : Θ × (X × Z)) := dataLoss L V φ (Function.update θ j p.1) p.2
  have hU (k : Fin L) : ContDiff ℝ 1 (fun p : Θ × (X × Z) => Function.update θ j p.1 k) := by
    by_cases hk : k = j
    · subst k
      simpa only [Function.update_self] using (contDiff_fst : ContDiff ℝ 1 (Prod.fst : Θ × (X × Z) → Θ))
    · simpa [Function.update_of_ne hk] using
        (contDiff_const (c := θ k) : ContDiff ℝ 1 (fun _ : Θ × (X × Z) => θ k))
  have hz := contDiff_forwardState L hφ (V.contDiff.comp (contDiff_fst.comp contDiff_snd))
    hU (Fin.last L)
  have hF : ContDiff ℝ 1 F :=
    ((hz.sub (contDiff_snd.comp contDiff_snd)).norm_sq ℝ).div_const 2
  rw [← integral_smul]
  exact hasGradientAt_integral_of_compact_support ρ hc F hF (θ j) _
    (fun xy => hasGradientAt_layerSampleLoss L φ hφ θ (V xy.1) xy.2 j)

end CompositionalNetwork
