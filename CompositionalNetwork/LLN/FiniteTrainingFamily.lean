module

public import CompositionalNetwork.TrainingFlow
public import CompositionalNetwork.DepthFlow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # A jointly continuous family of actual finite trained parameters
For the initialization expectation in B.4, the finite-depth ODE must
produce measurable outputs from random initial parameters. The closed-ball
Lipschitz estimate and deterministic speed bound give joint continuity
in time and initial layer vector, without bounding the initial support.
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped NNReal Topology

namespace CompositionalNetwork

section Abstract

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Joint continuity of an actual solution family for a bounded vector
field which is Lipschitz on each closed ball. The proof does not assume
a global Lipschitz constant for the finite training field. -/
theorem continuous_bounded_solutionFamily_on
    (f : P → P) (g : ℝ → P → P) {T B : ℝ}
    (hT : 0 ≤ T) (hB₀ : 0 ≤ B) (hB : ∀ x, ‖f x‖ ≤ B)
    (hLip : ∀ x r, ∃ K : ℝ≥0, LipschitzOnWith K f (closedBall x r))
    (h0 : ∀ x, g 0 x = x)
    (hDer : ∀ x t, t ∈ Icc (0 : ℝ) T →
      HasDerivWithinAt (fun t => g t x) (f (g t x)) (Icc 0 T) t) :
    Continuous (fun tx : Icc (0 : ℝ) T × P => g tx.1 tx.2) := by
  have hTime (x : P) (t u : Icc (0 : ℝ) T) :
      dist (g t x) (g u x) ≤ B * dist t u := by
    simpa only [dist_eq_norm, Subtype.dist_eq] using
      (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
        (hDer x) (fun v _ => hB (g v x)) u.property t.property
  let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
  have hDisp (x : P) (s : Icc (0 : ℝ) T) : dist (g s x) x ≤ B * T := by
    have h := hTime x s t₀
    change dist (g s x) (g 0 x) ≤ B * dist (s : ℝ) 0 at h
    rw [h0 x, Real.dist_eq, sub_zero, abs_of_nonneg s.property.1] at h
    exact h.trans (mul_le_mul_of_nonneg_left s.property.2 hB₀)
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t, x⟩
  obtain ⟨K, hK⟩ := hLip x (B * T + 1)
  have hBound (y : P) (hy : dist y x ≤ 1) (s : Icc (0 : ℝ) T) :
      g s y ∈ closedBall x (B * T + 1) :=
    (dist_triangle _ y _).trans (add_le_add (hDisp y s) hy)
  have hCompare (y : P) (hy : dist y x ≤ 1) (s : Icc (0 : ℝ) T) :
      dist (g s y) (g s x) ≤ Real.exp ((K : ℝ) * T) * dist y x := by
    have h :=
      dist_le_of_trajectories_ODE_of_mem (v := fun _ => f)
        (s := fun _ => closedBall x (B * T + 1))
        (fun _ _ => hK) (HasDerivWithinAt.continuousOn (hDer y))
        (fun u hu => depth_hasDerivWithinAt_Ici hu (hDer y u (Ico_subset_Icc_self hu)))
        (fun u hu => hBound y hy ⟨u, Ico_subset_Icc_self hu⟩)
        (HasDerivWithinAt.continuousOn (hDer x))
        (fun u hu => depth_hasDerivWithinAt_Ici hu (hDer x u (Ico_subset_Icc_self hu)))
        (fun u hu => hBound x (by simp) ⟨u, Ico_subset_Icc_self hu⟩)
        (by rw [h0 y, h0 x]) (s : ℝ) s.property
    rw [sub_zero, mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left s.property.2 K.coe_nonneg)) dist_nonneg)
  rw [Metric.continuousAt_iff]
  intro ε hε
  let C := B + Real.exp ((K : ℝ) * T)
  let δ := min 1 (ε / (C + 1))
  have hC : 0 ≤ C := add_nonneg hB₀ (Real.exp_nonneg _)
  have hC1 : 0 < C + 1 := by linarith
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε hC1)
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨u, y⟩ hxy
  have hparts : dist u t < δ ∧ dist y x < δ := max_lt_iff.mp hxy
  have hy : dist y x ≤ 1 := hparts.2.le.trans (min_le_left _ _)
  have hδC : C * δ < ε := by
    calc
      _ < (C + 1) * δ := by linarith
      _ ≤ (C + 1) * (ε / (C + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC1.le
      _ = _ := by field_simp
  calc
    dist (g u y) (g t x) ≤ dist (g u y) (g t y) + dist (g t y) (g t x) :=
      dist_triangle _ _ _
    _ ≤ B * dist u t + Real.exp ((K : ℝ) * T) * dist y x :=
      add_le_add (hTime y u t) (hCompare y hy t)
    _ ≤ B * δ + Real.exp ((K : ℝ) * T) * δ :=
      add_le_add (mul_le_mul_of_nonneg_left hparts.1.le hB₀)
        (mul_le_mul_of_nonneg_left hparts.2.le (Real.exp_nonneg _))
    _ = C * δ := by unfold C; ring
    _ < ε := hδC

end Abstract

section Training

variable {X Z Θ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] [ProperSpace Θ]

/-- The exact finite training solutions can be selected jointly
continuously in time and all initial layer parameters. In particular,
sampling initial parameters via the product of the depth marginals
gives a measurable finite trained network at any fixed time. -/
theorem finite_training_family_on
    (ρ : Measure (X × Z)) [IsProbabilityMeasure ρ] (hc : IsCompact ρ.support)
    (L : ℕ+) (V : X →L[ℝ] Z) (φ : Z → Θ → Z)
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) {C : ℝ}
    (hC : 0 ≤ C) (hzero : ∀ a, φ 0 a = 0)
    (hDz : ∀ z a, ‖fderiv ℝ (fun w => φ w a) z‖ ≤ C)
    (hDθ : ∀ z a, ‖fderiv ℝ (φ z) a‖ ≤ C) {T : ℝ} (hT : 0 ≤ T) :
    let f := layerVelocity ρ hc L V φ (hφ.of_le (by decide))
    ∃ g : ℝ → (Fin L → Θ) → (Fin L → Θ),
      (∀ x, g 0 x = x) ∧
      (∀ x t, t ∈ Icc (0 : ℝ) T →
        HasDerivWithinAt (fun t => g t x) (f (g t x)) (Icc 0 T) t) ∧
      Continuous (fun tx : Icc (0 : ℝ) T × (Fin L → Θ) => g tx.1 tx.2) := by
  intro f
  classical
  have hf (x : Fin L → Θ) := finite_training_flow_on ρ hc L V φ hφ hC hzero hDz hDθ x hT
  choose g hg₀ hg _ using hf
  let B := ∫ xy : X × Z, C * (Real.exp C * (Real.exp C * ‖V xy.1‖ + ‖xy.2‖)) ∂ρ
  have hB : 0 ≤ B := integral_nonneg fun _ => by positivity
  have hSpeed (θ : Fin L → Θ) : ‖f θ‖ ≤ B :=
    (pi_norm_le_iff_of_nonneg hB).mpr
      (fun j => norm_layerVelocity_le ρ hc L V φ (hφ.of_le (by decide)) hC hzero hDz hDθ θ j)
  exact ⟨fun t x => g x t, hg₀, hg, continuous_bounded_solutionFamily_on
    f (fun t x => g x t) hT hB hSpeed
    (exists_lipschitzOnWith_layerVelocity_closedBall ρ hc L V φ hφ) hg₀ hg⟩

end Training

end CompositionalNetwork
