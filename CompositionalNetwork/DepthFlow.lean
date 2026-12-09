module

public import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Normed.Group.Uniform

/-! # Time-dependent depth flow on finite intervals

A globally Lipschitz-in-state field that vanishes at zero has a unique
solution on any prescribed finite interval. A bounded truncation is only an
existence device: Grönwall proves it never changes the solution.
-/

@[expose] public section

open Set Metric Filter
open scoped Topology NNReal

namespace CompositionalNetwork

variable {E : Type*} [NormedAddCommGroup E]

private noncomputable def depthCutoff (R : ℝ) (x : E) : ℝ :=
  max 0 (min 1 (R + 1 - ‖x‖))

private theorem depthCutoff_nonneg (R : ℝ) (x : E) : 0 ≤ depthCutoff R x :=
  le_max_left _ _

private theorem depthCutoff_le_one (R : ℝ) (x : E) : depthCutoff R x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private theorem depthCutoff_eq_one {R : ℝ} {x : E} (h : ‖x‖ ≤ R) : depthCutoff R x = 1 := by
  simp [depthCutoff, min_eq_left (by linarith : 1 ≤ R + 1 - ‖x‖)]

private theorem depthCutoff_eq_zero {R : ℝ} {x : E} (h : R + 1 ≤ ‖x‖) :
    depthCutoff R x = 0 := by
  have h₀ : R + 1 - ‖x‖ ≤ 0 := sub_nonpos.mpr h
  simp [depthCutoff, min_eq_right (h₀.trans zero_le_one), max_eq_left h₀]

private theorem lipschitzWith_depthCutoff (R : ℝ) :
    LipschitzWith 1 (depthCutoff (E := E) R) := by
  have h : LipschitzWith 1 (fun x : E => R + 1 - ‖x‖) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, show (R + 1 - ‖x‖) - (R + 1 - ‖y‖) = ‖y‖ - ‖x‖ by ring,
      dist_eq_norm, NNReal.coe_one, one_mul, norm_sub_rev]
    exact abs_norm_sub_norm_le y x
  exact (h.const_min 1).const_max 0

variable [NormedSpace ℝ E]

private theorem truncated_lipschitzWith {f : E → E} {K : ℝ≥0}
    (hK : LipschitzWith K f) (h0 : f 0 = 0) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith ⟨(K : ℝ) + K * (R + 1), by positivity⟩
      (fun x => depthCutoff R x • f x) := by
  have hnorm (x : E) : ‖f x‖ ≤ (K : ℝ) * ‖x‖ := by
    simpa only [h0, sub_zero] using hK.norm_sub_le x 0
  have aux (x y : E) (hy : ‖y‖ ≤ R + 1) :
      ‖depthCutoff R x • f x - depthCutoff R y • f y‖ ≤
        ((K : ℝ) + K * (R + 1)) * ‖x - y‖ := by
    have he : depthCutoff R x • f x - depthCutoff R y • f y =
        depthCutoff R x • (f x - f y) + (depthCutoff R x - depthCutoff R y) • f y := by
      rw [smul_sub, sub_smul]
      abel
    have hdiff : ‖depthCutoff R x - depthCutoff R y‖ ≤ ‖x - y‖ := by
      simpa only [NNReal.coe_one, one_mul] using (lipschitzWith_depthCutoff R).norm_sub_le x y
    rw [he]
    calc
      _ ≤ ‖depthCutoff R x • (f x - f y)‖ + ‖(depthCutoff R x - depthCutoff R y) • f y‖ :=
        norm_add_le _ _
      _ ≤ (K : ℝ) * ‖x - y‖ + ‖x - y‖ * (K * (R + 1)) := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (depthCutoff_nonneg R x)]
        apply add_le_add
        · exact (mul_le_of_le_one_left (norm_nonneg _) (depthCutoff_le_one R x)).trans
            (hK.norm_sub_le x y)
        · exact mul_le_mul hdiff ((hnorm y).trans (mul_le_mul_of_nonneg_left hy K.coe_nonneg))
            (norm_nonneg _) (norm_nonneg _)
      _ = _ := by ring
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  change ‖depthCutoff R x • f x - depthCutoff R y • f y‖ ≤
    ((K : ℝ) + K * (R + 1)) * ‖x - y‖
  by_cases hy : ‖y‖ ≤ R + 1
  · exact aux x y hy
  by_cases hx : ‖x‖ ≤ R + 1
  · rw [norm_sub_rev (depthCutoff R x • f x), norm_sub_rev x]
    exact aux y x hx
  · rw [depthCutoff_eq_zero (le_of_not_ge hx), depthCutoff_eq_zero (le_of_not_ge hy),
      zero_smul, zero_smul, sub_self, norm_zero]
    positivity

/-- A within-interval derivative yields the right derivative strictly before
the right endpoint, including at the left endpoint. -/
theorem depth_hasDerivWithinAt_Ici {g : ℝ → E} {v : E} {T t : ℝ}
    (ht : t ∈ Ico 0 T) (hg : HasDerivWithinAt g v (Icc 0 T) t) :
    HasDerivWithinAt g v (Ici t) t := by
  apply hg.mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Iio T, Iio_mem_nhds ht.2, fun x hx => ⟨ht.1.trans hx.2, hx.1.le⟩⟩

/-- Time-dependent existence, uniqueness and the standard exponential
displacement-in-norm estimate, with no boundedness assumption on the field. -/
theorem depthFlow_exists_unique [CompleteSpace E] (f : ℝ → E → E) (K : ℝ≥0)
    {T : ℝ} (hT : 0 ≤ T)
    (hL : ∀ t ∈ Icc 0 T, LipschitzWith K (f t))
    (hc : ∀ x, ContinuousOn (fun t => f t x) (Icc 0 T))
    (hzero : ∀ t ∈ Icc 0 T, f t 0 = 0) (x₀ : E) :
    ∃ g : ℝ → E, g 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt g (f t (g t)) (Icc 0 T) t) ∧
      (∀ t ∈ Icc 0 T, ‖g t‖ ≤ ‖x₀‖ * Real.exp ((K : ℝ) * t)) ∧
      ∀ g' : ℝ → E, g' 0 = x₀ →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt g' (f t (g' t)) (Icc 0 T) t) →
        EqOn g g' (Icc 0 T) := by
  have hF (t : ℝ) (ht : t ∈ Icc 0 T) (x : E) : ‖f t x‖ ≤ (K : ℝ) * ‖x‖ := by
    simpa only [hzero t ht, sub_zero] using (hL t ht).norm_sub_le x 0
  let R := ‖x₀‖ * Real.exp ((K : ℝ) * T) + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let B : ℝ≥0 := ⟨(K : ℝ) * (R + 1), by positivity⟩
  let J : ℝ≥0 := ⟨(K : ℝ) + K * (R + 1), by positivity⟩
  let A := B * Real.toNNReal T + 1
  let F (t : ℝ) (x : E) := depthCutoff R x • f t x
  have hgrowth (t : ℝ) (ht : t ∈ Icc 0 T) (x : E) :
      ‖F t x‖ ≤ (K : ℝ) * ‖x‖ := by
    dsimp only [F]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (depthCutoff_nonneg R x)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (depthCutoff_le_one R x)).trans (hF t ht x)
  let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
  have hpl : IsPicardLindelof F t₀ x₀ A 0 B J := by
    constructor
    · exact fun t ht => (truncated_lipschitzWith (hL t ht) (hzero t ht) hR).lipschitzOnWith
    · exact fun x _ => continuousOn_const.smul (hc x)
    · intro t ht x _
      by_cases hx : ‖x‖ ≤ R + 1
      · exact (hgrowth t ht x).trans (mul_le_mul_of_nonneg_left hx K.coe_nonneg)
      · dsimp only [F]
        rw [depthCutoff_eq_zero (le_of_not_ge hx), zero_smul, norm_zero]
        exact B.coe_nonneg
    · change (B : ℝ) * max (T - 0) (0 - 0) ≤ (A : ℝ) - 0
      simp only [sub_zero, sub_self, max_eq_left hT, A, NNReal.coe_add, NNReal.coe_mul,
        NNReal.coe_one, Real.toNNReal_of_nonneg hT]
      change (B : ℝ) * T ≤ (B : ℝ) * T + 1
      linarith
  obtain ⟨g, hg0, hg⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change g 0 = x₀ at hg0
  have hbound (t : ℝ) (ht : t ∈ Icc 0 T) : ‖g t‖ ≤ ‖x₀‖ * Real.exp ((K : ℝ) * t) := by
    have hb := norm_le_gronwallBound_of_norm_deriv_right_le
      (δ := ‖x₀‖) (K := (K : ℝ)) (ε := 0)
      (HasDerivWithinAt.continuousOn hg)
      (fun u hu => depth_hasDerivWithinAt_Ici hu (hg u (Ico_subset_Icc_self hu)))
      (by rw [hg0])
      (fun u hu => by simpa only [add_zero] using hgrowth u (Ico_subset_Icc_self hu) (g u))
      t ht
    simpa only [sub_zero, gronwallBound_ε0] using hb
  have hExact (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt g (f t (g t)) (Icc 0 T) t := by
    have hb : ‖g t‖ ≤ R := (hbound t ht).trans (by
      dsimp [R]
      have hmon := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg)
      exact (mul_le_mul_of_nonneg_left hmon (norm_nonneg x₀)).trans (by linarith))
    simpa only [F, depthCutoff_eq_one hb, one_smul] using hg t ht
  refine ⟨g, hg0, hExact, hbound, ?_⟩
  intro g' hg'0 hg'
  exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ)
    (fun t ht => (hL t (Ico_subset_Icc_self ht)).lipschitzOnWith)
    (HasDerivWithinAt.continuousOn hExact)
    (fun t ht => depth_hasDerivWithinAt_Ici ht (hExact t (Ico_subset_Icc_self ht)))
    (fun _ _ => mem_univ _)
    (HasDerivWithinAt.continuousOn hg')
    (fun t ht => depth_hasDerivWithinAt_Ici ht (hg' t (Ico_subset_Icc_self ht)))
    (fun _ _ => mem_univ _)
    (hg0.trans hg'0.symm)

end CompositionalNetwork
