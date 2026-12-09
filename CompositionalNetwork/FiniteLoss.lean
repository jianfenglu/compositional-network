module

public import CompositionalNetwork.Finite
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Support

/-! # The finite network and its population loss (Section 2.1) -/

@[expose] public section
open MeasureTheory
namespace CompositionalNetwork

variable {X Z Θ D : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]


/-- Each forward state inherits the joint smoothness of the block, initial state and parameters. -/
theorem contDiff_forwardState [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {n : WithTop ℕ∞} (L : ℕ+) {φ : Z → Θ → Z}
    (hφ : ContDiff ℝ n (Function.uncurry φ)) {x : D → Z} (hx : ContDiff ℝ n x)
    {θ : D → Fin L → Θ} (hθ : ∀ j, ContDiff ℝ n (fun a => θ a j)) (i : Fin (L.val + 1)) :
    ContDiff ℝ n (fun a => forwardState L φ (θ a) (x a) i) := by
  induction i using Fin.induction with
  | zero => simpa only [forwardState_zero] using hx
  | succ j ih =>
    exact ih.add (contDiff_const.smul (hφ.comp (ih.prodMk (hθ j))))

/-- Continuity in the input only needs a continuous block at the fixed parameters. -/
theorem continuous_forwardState (L : ℕ+) {φ : Z → Θ → Z}
    (hφ : ∀ a, Continuous (fun z => φ z a)) (θ : Fin L → Θ) (i : Fin (L.val + 1)) :
    Continuous (fun z => forwardState L φ θ z i) := by
  induction i using Fin.induction with
  | zero => exact continuous_id
  | succ j ih => exact ih.add (continuous_const.smul ((hφ (θ j)).comp ih))

/-- Data integrand in (2). The input embedding and the label belong to the same data pair. -/
noncomputable def dataLoss (L : ℕ+) (V : X →L[ℝ] Z) (φ : Z → Θ → Z) (θ : Fin L → Θ)
    (xy : X × Z) : ℝ := sampleLoss (networkOutput L φ θ (V xy.1)) xy.2

theorem continuous_dataLoss (L : ℕ+) (V : X →L[ℝ] Z) {φ : Z → Θ → Z}
    (hφ : ∀ a, Continuous (fun z => φ z a)) (θ : Fin L → Θ) :
    Continuous (dataLoss L V φ θ) := by
  have hz := (continuous_forwardState L hφ θ (Fin.last L)).comp (V.continuous.comp
    (continuous_fst : Continuous (Prod.fst : X × Z → X)))
  exact ((hz.sub continuous_snd).norm.pow 2).div_const 2

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]

/-- The loss integrand is integrable for every compactly supported data probability law. -/
theorem integrable_dataLoss (ρ : Measure (X × Z)) [IsFiniteMeasure ρ] (hc : IsCompact ρ.support)
    (L : ℕ+) (V : X →L[ℝ] Z) {φ : Z → Θ → Z} (hφ : ∀ a, Continuous (fun z => φ z a))
    (θ : Fin L → Θ) : Integrable (dataLoss L V φ θ) ρ := by
  have h := (continuous_dataLoss L V hφ θ).continuousOn.integrableOn_compact (μ := ρ) hc
  change Integrable _ (ρ.restrict ρ.support) at h
  rwa [Measure.restrict_eq_self_of_ae_mem (s := ρ.support) ρ.support_mem_ae] at h

/-- Population loss (2) for a fixed parameter vector and a joint law on input–label pairs. -/
noncomputable def populationLoss [BorelSpace X] [SecondCountableTopology X]
    [BorelSpace Z] [SecondCountableTopology Z] (ρ : Measure (X × Z)) [IsProbabilityMeasure ρ]
    (_hc : IsCompact ρ.support) (L : ℕ+) (V : X →L[ℝ] Z) (φ : Z → Θ → Z)
    (_hφ : ∀ a, Continuous (fun z => φ z a)) (θ : Fin L → Θ) : ℝ :=
  ∫ xy, dataLoss L V φ θ xy ∂ρ

/-- Equation (2) with the half factor outside the expectation as in the manuscript. -/
theorem populationLoss_eq_half_integral (ρ : Measure (X × Z)) [IsProbabilityMeasure ρ]
    (hc : IsCompact ρ.support) (L : ℕ+) (V : X →L[ℝ] Z) (φ : Z → Θ → Z)
    (hφ : ∀ a, Continuous (fun z => φ z a)) (θ : Fin L → Θ) :
    populationLoss ρ hc L V φ hφ θ =
      (∫ xy : X × Z, ‖networkOutput L φ θ (V xy.1) - xy.2‖ ^ 2 ∂ρ) / 2 := by
  simp only [populationLoss, dataLoss, sampleLoss, div_eq_inv_mul, integral_const_mul]

end CompositionalNetwork
