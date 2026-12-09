module

public import CompositionalNetwork.LLN.AveragedDepth
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Deterministic depth ODE estimates used by the fixed-time LLN

The actual forward equation (6), once solved, gives its norm and depth
regularity bounds (14) and (17) directly from linear growth in the state.
This module does not construct the time-evolving parameter law.
-/

namespace CompositionalNetwork

open Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The norm and depth Lipschitz estimates for a solved depth ODE with
linear growth. No regularity outside the closed depth interval is used. -/
theorem depthState_bounds_of_derivWithin
    (q w : ℝ → E) {C : ℝ} (hC : 0 ≤ C)
    (hEq : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt q (w s) (Icc (0 : ℝ) 1) s)
    (hGrowth : ∀ s ∈ Icc (0 : ℝ) 1, ‖w s‖ ≤ C * ‖q s‖) :
    (∀ s ∈ Icc (0 : ℝ) 1, ‖q s‖ ≤ Real.exp C * ‖q 0‖) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
        ‖q r - q s‖ ≤ (C * (Real.exp C * ‖q 0‖)) * |r - s|) := by
  have hRight (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) :
      HasDerivWithinAt q (w s) (Ici s) s :=
    (hEq s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
  have hCont : ContinuousOn q (Icc (0 : ℝ) 1) :=
    fun s hs => (hEq s hs).continuousWithinAt
  have hNorm (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖q s‖ ≤ Real.exp C * ‖q 0‖ := by
    have hG := norm_le_gronwallBound_of_norm_deriv_right_le (ε := 0) hCont hRight
      (le_refl ‖q 0‖) (fun v hv => by simpa using hGrowth v (Ico_subset_Icc_self hv)) s hs
    rw [gronwallBound_ε0, sub_zero] at hG
    calc
      _ ≤ ‖q 0‖ * Real.exp (C * s) := hG
      _ ≤ ‖q 0‖ * Real.exp C :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hs.2])) (norm_nonneg _)
      _ = _ := mul_comm _ _
  have hDiffLe (r s : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (hrs : r ≤ s) :
      ‖q s - q r‖ ≤ (C * (Real.exp C * ‖q 0‖)) * (s - r) := by
    have hsub : Icc r s ⊆ Icc (0 : ℝ) 1 := fun v hv =>
      ⟨hr.1.trans hv.1, hv.2.trans hs.2⟩
    apply norm_image_sub_le_of_norm_deriv_le_segment'
      (f' := w) (fun v hv => (hEq v (hsub hv)).mono hsub) ?_ s ⟨hrs, le_rfl⟩
    intro v hv
    have hv' := hsub (Ico_subset_Icc_self hv)
    exact (hGrowth v hv').trans (mul_le_mul_of_nonneg_left (hNorm v hv') hC)
  refine ⟨hNorm, ?_⟩
  intro r hr s hs
  rcases le_total r s with hrs | hsr
  · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hrs), neg_sub]
    exact hDiffLe r s hr hs hrs
  · rw [abs_of_nonneg (sub_nonneg.mpr hsr)]
    exact hDiffLe s r hs hr hsr

variable [CompleteSpace E]

/-- The integral increment used by Euler follows from the same solved
depth equation when the averaged field is jointly regular in the exact
state and depth sense of Appendix A.2. -/
theorem depthState_integralIncrement_of_derivWithin
    (A : ℝ → E → E) (q : ℝ → E) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hEq : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt q (A s (q s)) (Icc (0 : ℝ) 1) s)
    (hGrowth : ∀ s ∈ Icc (0 : ℝ) 1, ‖A s (q s)‖ ≤ C * ‖q s‖)
    (hState : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x y, ‖A s x - A s y‖ ≤ C * ‖x - y‖)
    (hDepth : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
      ‖A r x - A s x‖ ≤ D * |r - s| * ‖x‖)
    (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    q b - q a = ∫ r in a..b, A r (q r) := by
  let M : ℝ := Real.exp C * ‖q 0‖
  have hM : 0 ≤ M := by positivity
  obtain ⟨hBound, hLip⟩ := depthState_bounds_of_derivWithin q (fun s => A s (q s)) hC hEq hGrowth
  have hL : LipschitzOnWith ⟨C * (C * M) + D * M, by positivity⟩ (fun r => A r (q r))
      (Icc (0 : ℝ) 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro r hr s hs
    simpa only [dist_eq_norm, Real.norm_eq_abs] using
      norm_averagedDepthIntegrand_sub_le A q hC hD hState hDepth hLip hBound hr hs
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := fun v hv =>
    ⟨ha.1.trans hv.1, hv.2.trans hb.2⟩
  have hInt : IntervalIntegrable (fun r => A r (q r)) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab (hL.continuousOn.mono hsub)
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (fun s hs => ((hEq s (hsub hs)).mono hsub).continuousWithinAt) ?_ hInt
  intro s hs
  have hsIn : s ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans_lt hs.1, hs.2.trans_le hb.2⟩
  exact ((hEq s (Ioo_subset_Icc_self hsIn)).hasDerivAt (Icc_mem_nhds hsIn.1 hsIn.2)).hasDerivWithinAt

end CompositionalNetwork
