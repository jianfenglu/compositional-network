module

public import CompositionalNetwork.ContinuumSelfConsistent
public import CompositionalNetwork.ContinuumVolterra
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Uniqueness from the native pointwise characteristic equation

The bounded-displacement proof need not assume that a competing
continuum candidate was already differentiable in the sup norm.
A uniform bound on its actual evaluated velocities gives time
Lipschitz continuity in that norm. Evaluation of its integral equation
then recovers the ambient Banach derivative.
-/

namespace CompositionalNetwork

open Set MeasureTheory
open scoped BoundedContinuousFunction

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

/-- A bounded continuous displacement curve satisfying the genuine
evaluated field at every label is a solution of the sup-norm ODE,
without assuming sup-norm continuity or differentiability upfront. -/
theorem hasDerivWithinAt_displacement_of_evaluated
    {T B : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B)
    (A : (P →ᵇ P) → (P →ᵇ P)) (hA : Continuous A)
    (u : ℝ → (P →ᵇ P))
    (hBound : ∀ t ∈ Icc (0 : ℝ) T, ∀ a, ‖A (u t) a‖ ≤ B)
    (hEval : ∀ t ∈ Icc (0 : ℝ) T, ∀ a,
      HasDerivWithinAt (fun r => u r a) (A (u t) a) (Icc 0 T) t) :
    ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt u (A (u t)) (Icc 0 T) t := by
  have hOrdered (t s : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (hs : s ∈ Icc (0 : ℝ) T) (h : t ≤ s) :
      ‖u s - u t‖ ≤ B * (s - t) := by
    apply (BoundedContinuousFunction.norm_le (mul_nonneg hB (sub_nonneg.mpr h))).mpr
    intro a
    have hsub : Icc t s ⊆ Icc (0 : ℝ) T := fun r hr => ⟨ht.1.trans hr.1, hr.2.trans hs.2⟩
    exact norm_image_sub_le_of_norm_deriv_le_segment'
      (fun r hr => (hEval r (hsub hr) a).mono hsub)
      (fun r hr => hBound r (hsub (Ico_subset_Icc_self hr)) a) s ⟨h, le_rfl⟩
  have hUL : LipschitzOnWith ⟨B, hB⟩ u (Icc (0 : ℝ) T) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro r hr s hs
    simp only [dist_eq_norm, Real.norm_eq_abs]
    rcases le_total r s with hrs | hsr
    · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hrs), neg_sub]
      exact hOrdered r s hr hs hrs
    · rw [abs_of_nonneg (sub_nonneg.mpr hsr)]
      exact hOrdered s r hs hr hsr
  let f (t : ℝ) := A (u (continuumTimeClamp hT t))
  have hcoe (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : f t = A (u t) := by
    dsimp only [f]
    rw [coe_continuumTimeClamp hT ht]
  have hUc : Continuous (fun t : Icc (0 : ℝ) T => u t) :=
    continuousOn_iff_continuous_restrict.mp hUL.continuousOn
  have hFc : Continuous f := hA.comp (hUc.comp (continuous_continuumTimeClamp hT))
  have hIntEq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      u t = u 0 + ∫ r in 0..t, f r := by
    ext a
    let e : (P →ᵇ P) →L[ℝ] P := BoundedContinuousFunction.evalCLM ℝ a
    let q (r : ℝ) := u r a
    have hi : IntervalIntegrable (fun r => e (f r)) volume 0 t := (e.continuous.comp hFc).intervalIntegrable _ _
    have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right ht.2
    have hsubint (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) t) : r ∈ Ioo (0 : ℝ) T :=
      ⟨hr.1, hr.2.trans_le ht.2⟩
    have hq : (∫ r in 0..t, e (f r)) = q t - q 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
        (fun r hr => ((hEval r (hsub hr) a).mono hsub).continuousWithinAt) ?_ hi
      intro r hr
      have hri := hsubint r hr
      rw [hcoe r (Ioo_subset_Icc_self hri)]
      exact ((hEval r (Ioo_subset_Icc_self hri) a).hasDerivAt
        (Icc_mem_nhds hri.1 hri.2)).hasDerivWithinAt
    change q t = q 0 + e (∫ r in 0..t, f r)
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm e (hFc.intervalIntegrable _ _), hq]
    abel
  intro t ht
  have hDeriv := intervalIntegral.integral_hasDerivAt_right (hFc.intervalIntegrable 0 t)
    hFc.aestronglyMeasurable.stronglyMeasurableAtFilter hFc.continuousAt
  have H := (hDeriv.const_add (u 0)).hasDerivWithinAt (s := Icc 0 T)
  rw [hcoe t ht] at H
  exact H.congr_of_mem hIntEq ht

end CompositionalNetwork
