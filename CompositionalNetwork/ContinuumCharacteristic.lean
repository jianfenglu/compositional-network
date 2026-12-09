module

public import CompositionalNetwork.ContinuumMoment
public import Mathlib.Analysis.ODE.PicardLindelof

@[expose] public section

/-!
# Coordinate characteristics of a prescribed continuum velocity

A bounded velocity, continuous in training time and uniformly Lipschitz
in depth and parameter, has a jointly continuous coordinate flow on the
entire prescribed time interval. This is the characteristic subproblem of
Appendix A.1, not the fixed point over self-consistent path laws.
-/

namespace CompositionalNetwork

open Set MeasureTheory Metric
open scoped NNReal

variable {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [CompleteSpace Θ]

/-- Coordinate flow for a prescribed admissible velocity, with the actual
closed time interval and joint continuity in time, depth and label.
Its depth/label estimate is (16); its time estimate is (20). -/
theorem exists_coordinateCharacteristic
    (v : ℝ → Depth → Θ → Θ) {C B T : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hLip : ∀ t ∈ Icc (0 : ℝ) T, ∀ r s : Depth, ∀ a b : Θ,
      ‖v t r a - v t s b‖ ≤ C * ‖a - b‖ + C * |(r : ℝ) - (s : ℝ)|)
    (hBound : ∀ t ∈ Icc (0 : ℝ) T, ∀ s a, ‖v t s a‖ ≤ B)
    (hTime : ∀ s a, ContinuousOn (fun t => v t s a) (Icc (0 : ℝ) T)) :
    ∃ G : ℝ → Depth → Θ → Θ,
      (∀ s a, G 0 s a = a) ∧
      (∀ s a t, t ∈ Icc (0 : ℝ) T → HasDerivWithinAt
        (fun u => G u s a) (v t s (G t s a)) (Icc 0 T) t) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ r s : Depth, ∀ a b,
        ‖G t r a - G t s b‖ ≤ (‖a - b‖ + |(r : ℝ) - (s : ℝ)|) * Real.exp (C * T)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ t' ∈ Icc (0 : ℝ) T, ∀ s a,
        ‖G t s a - G t' s a‖ ≤ B * |t - t'|) ∧
      Continuous (fun pt : Icc (0 : ℝ) T × Depth × Θ => G pt.1 pt.2.1 pt.2.2) := by
  let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
  let R : ℝ≥0 := ⟨B * T + 1, by positivity⟩
  let K : ℝ≥0 := ⟨C, hC⟩
  let M : ℝ≥0 := ⟨B, hB⟩
  have hEx (s : Depth) (a : Θ) :
      ∃ g : ℝ → Θ, g 0 = a ∧ ∀ t ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt g (v t s (g t)) (Icc 0 T) t := by
    have hPicard : IsPicardLindelof (fun t b => v t s b) t₀ a R 0 M K := by
      constructor
      · intro t ht
        apply (LipschitzWith.of_dist_le_mul ?_).lipschitzOnWith
        intro x y
        simpa only [dist_eq_norm, sub_self, abs_zero, mul_zero, add_zero, K] using hLip t ht s s x y
      · intro x _
        exact hTime s x
      · intro t ht x _
        exact hBound t ht s x
      · change B * max (T - 0) (0 - 0) ≤ B * T + 1 - 0
        simp [hT]
    exact hPicard.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose g hg using hEx
  let G (t : ℝ) (s : Depth) (a : Θ) := g s a t
  have hG0 (s : Depth) (a : Θ) : G 0 s a = a := (hg s a).1
  have hGD (s : Depth) (a : Θ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      HasDerivWithinAt (fun u => G u s a) (v t s (G t s a)) (Icc 0 T) t :=
    (hg s a).2 t ht
  have hGS (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (r s : Depth) (a b : Θ) :
      ‖G t r a - G t s b‖ ≤ (‖a - b‖ + |(r : ℝ) - (s : ℝ)|) * Real.exp (C * T) := by
    have h := norm_characteristic_sub_le hC hLip r s (hGD r a) (hGD s b) t ht
    simpa only [hG0] using h
  have hTimeOrdered (t t' : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (ht' : t' ∈ Icc (0 : ℝ) T)
      (hle : t ≤ t') (s : Depth) (a : Θ) :
      ‖G t' s a - G t s a‖ ≤ B * (t' - t) := by
    have hsub : Icc t t' ⊆ Icc (0 : ℝ) T := fun u hu =>
      ⟨ht.1.trans hu.1, hu.2.trans ht'.2⟩
    exact norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u hu => (hGD s a u (hsub hu)).mono hsub)
      (fun u hu => hBound u (hsub (Ico_subset_Icc_self hu)) s (G u s a)) t' ⟨hle, le_rfl⟩
  have hGT (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (t' : ℝ) (ht' : t' ∈ Icc (0 : ℝ) T)
      (s : Depth) (a : Θ) : ‖G t s a - G t' s a‖ ≤ B * |t - t'| := by
    rcases le_total t t' with hle | hle
    · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      exact hTimeOrdered t t' ht ht' hle s a
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hTimeOrdered t' t ht' ht hle s a
  refine ⟨G, hG0, hGD, hGS, hGT, ?_⟩
  have hLC : LipschitzWith ⟨B + 2 * Real.exp (C * T), by positivity⟩
      (fun pt : Icc (0 : ℝ) T × Depth × Θ => G pt.1 pt.2.1 pt.2.2) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hxTime : |(x.1 : ℝ) - (y.1 : ℝ)| ≤ dist x y := by
      simpa only [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq] using
        (le_max_left (dist x.1 y.1) (dist x.2 y.2))
    have hxDepth : |(x.2.1 : ℝ) - (y.2.1 : ℝ)| ≤ dist x y := by
      rw [Prod.dist_eq]
      exact (show dist x.2.1 y.2.1 ≤ dist x.2 y.2 by rw [Prod.dist_eq]; exact le_max_left _ _).trans
        (le_max_right _ _)
    have hxState : ‖x.2.2 - y.2.2‖ ≤ dist x y := by
      rw [← dist_eq_norm, Prod.dist_eq]
      exact (show dist x.2.2 y.2.2 ≤ dist x.2 y.2 by rw [Prod.dist_eq]; exact le_max_right _ _).trans
        (le_max_right _ _)
    rw [dist_eq_norm]
    calc
      _ ≤ ‖G x.1 x.2.1 x.2.2 - G y.1 x.2.1 x.2.2‖ +
          ‖G y.1 x.2.1 x.2.2 - G y.1 y.2.1 y.2.2‖ := by
        simp only [← dist_eq_norm]
        exact dist_triangle _ _ _
      _ ≤ B * |(x.1 : ℝ) - (y.1 : ℝ)| +
          (‖x.2.2 - y.2.2‖ + |(x.2.1 : ℝ) - (y.2.1 : ℝ)|) * Real.exp (C * T) :=
        add_le_add (hGT _ x.1.property _ y.1.property _ _) (hGS _ y.1.property _ _ _ _)
      _ ≤ B * dist x y + (dist x y + dist x y) * Real.exp (C * T) :=
        add_le_add (mul_le_mul_of_nonneg_left hxTime hB)
          (mul_le_mul_of_nonneg_right (add_le_add hxState hxDepth) (Real.exp_nonneg _))
      _ = _ := by
        change _ = (B + 2 * Real.exp (C * T)) * dist x y
        ring
  exact hLC.continuous

end CompositionalNetwork
