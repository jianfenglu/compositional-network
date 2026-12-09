module

public import CompositionalNetwork.ContinuumDisplacementUniqueness

@[expose] public section

/-!
# Same-label uniqueness without an assumed Banach-space derivative

An evaluated characteristic difference with a common initial label and
velocity bounded by its true supremum-norm discrepancy is zero. This
comparison works without asking the vector residual to have a uniform
time derivative or even a Bochner primitive in the supremum norm.
-/

namespace CompositionalNetwork

open Set MeasureTheory
open scoped BoundedContinuousFunction Topology

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The deterministic same-label closure: absolute velocities can be
bounded just to obtain Lipschitz continuity of the supremum discrepancy.
The estimate that forces uniqueness is the exact coupled relative one. -/
theorem boundedContinuous_eq_zero_of_eval_deriv_le
    {T B L : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (u : ℝ → (P →ᵇ P)) (du : ℝ → P → P) (h₀ : u 0 = 0)
    (hD : ∀ t ∈ Icc (0 : ℝ) T, ∀ a,
      HasDerivWithinAt (fun r => u r a) (du t a) (Icc 0 T) t)
    (hAbs : ∀ t ∈ Icc (0 : ℝ) T, ∀ a, ‖du t a‖ ≤ B)
    (hRel : ∀ t ∈ Icc (0 : ℝ) T, ∀ a, ‖du t a‖ ≤ L * ‖u t‖) :
    ∀ t ∈ Icc (0 : ℝ) T, u t = 0 := by
  have hOrdered (t s : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (hs : s ∈ Icc (0 : ℝ) T) (h : t ≤ s) :
      ‖u s - u t‖ ≤ B * (s - t) := by
    apply (BoundedContinuousFunction.norm_le (mul_nonneg hB (sub_nonneg.mpr h))).mpr
    intro a
    have hsub : Icc t s ⊆ Icc (0 : ℝ) T := fun r hr => ⟨ht.1.trans hr.1, hr.2.trans hs.2⟩
    exact norm_image_sub_le_of_norm_deriv_le_segment'
      (fun r hr => (hD r (hsub hr) a).mono hsub)
      (fun r hr => hAbs r (hsub (Ico_subset_Icc_self hr)) a) s ⟨h, le_rfl⟩
  have hUL : LipschitzOnWith ⟨B, hB⟩ u (Icc (0 : ℝ) T) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro r hr s hs
    simp only [dist_eq_norm, Real.norm_eq_abs]
    rcases le_total r s with hrs | hsr
    · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hrs), neg_sub]
      exact hOrdered r s hr hs hrs
    · rw [abs_of_nonneg (sub_nonneg.mpr hsr)]
      exact hOrdered s r hs hr hsr
  let f (r : ℝ) := L * ‖u (continuumTimeClamp hT r)‖
  let M (t : ℝ) := ∫ r in 0..t, f r
  have hco (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : f t = L * ‖u t‖ := by
    rw [show f t = L * ‖u (continuumTimeClamp hT t)‖ from rfl, coe_continuumTimeClamp hT ht]
  have hUcont : Continuous (fun t : Icc (0 : ℝ) T => u t) :=
    continuousOn_iff_continuous_restrict.mp hUL.continuousOn
  have hf : Continuous f := continuous_const.mul ((hUcont.comp (continuous_continuumTimeClamp hT)).norm)
  have hMd (t : ℝ) : HasDerivAt M (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hM₀ : M 0 = 0 := intervalIntegral.integral_same
  have hPoint (a : P) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ‖u t a‖ ≤ M t := by
    apply image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun r hr => (hD r hr a).continuousWithinAt)
      (fun r hr => (hD r (Ico_subset_Icc_self hr) a).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hr))
      (by simp [h₀, hM₀]) hMd ?_ ht
    intro r hr
    rw [hco r (Ico_subset_Icc_self hr)]
    exact hRel r (Ico_subset_Icc_self hr) a
  have hNorm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ‖u t‖ ≤ M t :=
    BoundedContinuousFunction.norm_le_of_nonempty.mpr fun a => hPoint a t ht
  have hMn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : 0 ≤ M t := (norm_nonneg _).trans (hNorm t ht)
  intro t ht
  have hGr := norm_le_gronwallBound_of_norm_deriv_right_le (K := L) (ε := 0) (δ := 0)
    (fun s _ => (hMd s).continuousAt.continuousWithinAt)
    (fun s _ => (hMd s).hasDerivWithinAt) (by simp [hM₀]) ?_ t ht
  · rw [gronwallBound_ε0_δ0, Real.norm_eq_abs, abs_of_nonneg (hMn t ht)] at hGr
    exact norm_le_zero_iff.mp ((hNorm t ht).trans hGr)
  · intro s hs
    have hsi := Ico_subset_Icc_self hs
    rw [hco s hsi, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hL (norm_nonneg _)),
      Real.norm_eq_abs, abs_of_nonneg (hMn s hsi), add_zero]
    exact mul_le_mul_of_nonneg_left (hNorm s hsi) hL

end CompositionalNetwork
