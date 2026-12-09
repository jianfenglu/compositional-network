module

public import CompositionalNetwork.LLN.AveragedDepth
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# The exact backward Euler defect, Appendix B.3

The sampled Jacobian is evaluated at the incoming depth and acts on
the outgoing continuum adjoint. The extra term compared with forward
quadrature is therefore h times its bounded action on P(b)-P(a).
-/

namespace CompositionalNetwork
open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A backward interval increment gives order-h² quadrature error for
the actual incoming-Jacobian/outgoing-adjoint pair. -/
theorem norm_backwardEuler_defect_le
    (L : ℕ+) (A : ℝ → E →L[ℝ] E) (p : ℝ → E)
    {C D K M : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, ‖A s‖ ≤ C)
    (hALip : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖A r - A s‖ ≤ D * |r - s|)
    (hpLip : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖p r - p s‖ ≤ K * |r - s|)
    (hpB : ∀ s ∈ Icc (0 : ℝ) 1, ‖p s‖ ≤ M)
    (hODE : ∀ i : Fin L, p (llnDepthGrid L i.castSucc) - p (llnDepthGrid L i.succ) =
      ∫ r in llnDepthGrid L i.castSucc..llnDepthGrid L i.succ, A r (p r))
    (i : Fin L) :
    ‖(L.val : ℝ)⁻¹ • A (llnDepthGrid L i.castSucc) (p (llnDepthGrid L i.succ)) -
      (p (llnDepthGrid L i.castSucc) - p (llnDepthGrid L i.succ))‖ ≤
      (2 * C * K + D * M) * ((L.val : ℝ)⁻¹) ^ 2 := by
  let a := llnDepthGrid L i.castSucc
  let b := llnDepthGrid L i.succ
  let h : ℝ := (L.val : ℝ)⁻¹
  have hh : 0 ≤ h := by positivity
  have ha := llnDepthGrid_mem_unitInterval L i.castSucc
  have hb := llnDepthGrid_mem_unitInterval L i.succ
  have hab := llnDepthGrid_castSucc_le_succ L i
  have hstep : b - a = h := llnDepthGrid_succ_sub_castSucc L i
  let F (s : ℝ) (x : E) := -(A s x)
  let q (s : ℝ) := -(p s)
  have hFstate (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x y : E) :
      ‖F s x - F s y‖ ≤ C * ‖x - y‖ := by
    have H := (A s).le_opNorm (x - y)
    have he : F s x - F s y = -(A s (x - y)) := by simp [F]; abel
    rw [he, norm_neg]
    exact H.trans (mul_le_mul_of_nonneg_right (hA s hs) (norm_nonneg _))
  have hFdepth (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
      (x : E) : ‖F r x - F s x‖ ≤ D * |r - s| * ‖x‖ := by
    have he : F r x - F s x = -((A r - A s) x) := by simp [F]; abel
    rw [he, norm_neg]
    exact ((A r - A s).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hALip r hr s hs) (norm_nonneg _))
  have hFq (s : ℝ) : F s (q s) = A s (p s) := by simp [F, q]
  have hQuadrature := norm_averagedDepthEuler_defect_le L F q
    (B := C * K + D * M) (by positivity)
    (fun r hr s hs => norm_averagedDepthIntegrand_sub_le F q hC hD hFstate hFdepth
      (fun r hr s hs => by simpa only [q, neg_sub_neg, norm_sub_rev] using hpLip r hr s hs)
      (fun s hs => by simpa only [q, norm_neg] using hpB s hs) hr hs)
    (fun j => by
      simpa only [q, neg_sub_neg, hFq] using hODE j) i
  simp only [q, hFq, neg_sub_neg] at hQuadrature
  have hDiff : ‖h • A a (p b) - h • A a (p a)‖ ≤ C * K * h ^ 2 := by
    rw [← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
    have hP : ‖p b - p a‖ ≤ K * h := by
      simpa only [abs_of_nonneg (sub_nonneg.mpr hab), hstep, abs_of_nonneg hh] using hpLip b hb a ha
    calc
      _ ≤ h * (‖A a‖ * ‖p b - p a‖) := mul_le_mul_of_nonneg_left ((A a).le_opNorm _) hh
      _ ≤ h * (C * (K * h)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hA a ha) hP (norm_nonneg _) hC) hh
      _ = _ := by ring
  calc
    _ ≤ ‖h • A a (p b) - h • A a (p a)‖ +
        ‖h • A a (p a) - (p a - p b)‖ := by
      simp only [← dist_eq_norm]
      exact dist_triangle _ _ _
    _ ≤ C * K * h ^ 2 + (C * K + D * M) * h ^ 2 := add_le_add hDiff hQuadrature
    _ = _ := by ring

end CompositionalNetwork
