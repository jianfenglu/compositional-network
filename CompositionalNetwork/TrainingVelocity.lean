module

public import CompositionalNetwork.PopulationGradient
import CompositionalNetwork.FiniteBounds
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # The rescaled finite training vector field

Equation (5) and the layerwise velocity bound used in Remark 2.4.
The full vector field at a parameter vector is the function of the layer index.
-/

@[expose] public section

open MeasureTheory

namespace CompositionalNetwork

variable {X Z Θ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]

variable (ρ : Measure (X × Z)) [IsProbabilityMeasure ρ] (hc : IsCompact ρ.support)
  (L : ℕ+) (V : X →L[ℝ] Z) (φ : Z → Θ → Z) (hφ : ContDiff ℝ 1 (Function.uncurry φ))

/-- Right-hand side of the finite training ODE (5), as minus the depth times the layer gradient. -/
noncomputable def layerVelocity [ProperSpace Θ] (θ : Fin L → Θ) (j : Fin L) : Θ :=
  -(L.val : ℝ) • gradient (fun a => populationLoss ρ hc L V φ
    (fun b => hφ.continuous.comp (continuous_id.prodMk (continuous_const (y := b))))
    (Function.update θ j a)) (θ j)

variable [ProperSpace Θ]

/-- In (5) the time rescaling cancels the inverse-depth factor from (4). -/
theorem layerVelocity_eq_neg_integral (θ : Fin L → Θ) (j : Fin L) :
    let hdZ := fun a => hφ.differentiable_one.comp
      (differentiable_id.prodMk (differentiable_const (c := a)))
    layerVelocity ρ hc L V φ hφ θ j =
      -(∫ xy : X × Z, ContinuousLinearMap.adjoint
        (fderiv ℝ (φ (forwardState L φ θ (V xy.1) j.castSucc)) (θ j))
        (networkAdjoint L φ hdZ θ (V xy.1) xy.2 j.succ) ∂ρ) := by
  dsimp only [layerVelocity]
  rw [(hasGradientAt_layerPopulationLoss ρ hc L V φ hφ θ j).gradient, neg_smul, smul_smul]
  have hL : (L.val : ℝ) ≠ 0 := by exact_mod_cast L.property.ne'
  simp [hL]

/-- A parameter curve satisfies the vector ODE exactly when its individual layers
satisfy (5). Within-set derivatives also cover the endpoint of a training interval. -/
theorem hasDerivWithinAt_layerVelocity_iff (θ : ℝ → Fin L → Θ) (s : Set ℝ) (t : ℝ) :
    let hdZ := fun a => hφ.differentiable_one.comp
      (differentiable_id.prodMk (differentiable_const (c := a)))
    HasDerivWithinAt θ (layerVelocity ρ hc L V φ hφ (θ t)) s t ↔
      ∀ j : Fin L, HasDerivWithinAt (fun r => θ r j)
        (-(∫ xy : X × Z, ContinuousLinearMap.adjoint
          (fderiv ℝ (φ (forwardState L φ (θ t) (V xy.1) j.castSucc)) (θ t j))
          (networkAdjoint L φ hdZ (θ t) (V xy.1) xy.2 j.succ) ∂ρ)) s t := by
  dsimp only
  rw [hasDerivWithinAt_pi]
  simp only [layerVelocity_eq_neg_integral]

/-- An explicit data-dependent bound on (5), uniform in the depth, layer and parameters.
Compact support makes the dominating function integrable. -/
theorem norm_layerVelocity_le {C : ℝ} (hC : 0 ≤ C) (hzero : ∀ a, φ 0 a = 0)
    (hDz : ∀ z a, ‖fderiv ℝ (fun w => φ w a) z‖ ≤ C)
    (hDθ : ∀ z a, ‖fderiv ℝ (φ z) a‖ ≤ C) (θ : Fin L → Θ) (j : Fin L) :
    ‖layerVelocity ρ hc L V φ hφ θ j‖ ≤
      ∫ xy : X × Z, C * (Real.exp C * (Real.exp C * ‖V xy.1‖ + ‖xy.2‖)) ∂ρ := by
  let g (xy : X × Z) := C * (Real.exp C * (Real.exp C * ‖V xy.1‖ + ‖xy.2‖))
  have hg : Continuous g := continuous_const.mul (continuous_const.mul
    ((continuous_const.mul (V.continuous.comp continuous_fst).norm).add continuous_snd.norm))
  have hint := hg.continuousOn.integrableOn_compact (μ := ρ) hc
  change Integrable g (ρ.restrict ρ.support) at hint
  rw [Measure.restrict_eq_self_of_ae_mem (s := ρ.support) ρ.support_mem_ae] at hint
  rw [layerVelocity_eq_neg_integral, norm_neg]
  apply norm_integral_le_of_norm_le hint
  apply Filter.Eventually.of_forall
  intro xy
  let D := fderiv ℝ (φ (forwardState L φ θ (V xy.1) j.castSucc)) (θ j)
  have hdZ (a : Θ) : Differentiable ℝ (fun z => φ z a) :=
    hφ.differentiable_one.comp (differentiable_id.prodMk (differentiable_const (c := a)))
  let p := networkAdjoint L φ hdZ θ (V xy.1) xy.2 j.succ
  calc
    ‖ContinuousLinearMap.adjoint D p‖ ≤ ‖ContinuousLinearMap.adjoint D‖ * ‖p‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖D‖ * ‖p‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ g xy := mul_le_mul (hDθ _ _) (norm_networkAdjoint_le φ hC hzero hdZ hDz
      L θ (V xy.1) xy.2 j.succ) (norm_nonneg _) hC

end CompositionalNetwork
