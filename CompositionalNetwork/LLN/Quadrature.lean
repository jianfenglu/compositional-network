module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Deterministic local depth defect

This is the unscaled version of (126) in Appendix B.1 (printed p. 32)
of the pinned compositional networks manuscript. The same interval
quadrature interface can be used for the backward equation and for
the deterministic discretization terms in Appendix C.
-/

namespace CompositionalNetwork

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The left-endpoint Euler increment for a Lipschitz depth integrand
differs from its integral by at most C times the squared step size. -/
theorem norm_depthIntegral_sub_left_le (F : ℝ → E) {a b C : ℝ}
    (hab : a ≤ b) (hC : 0 ≤ C)
    (hInt : IntervalIntegrable F volume a b)
    (hLip : ∀ t ∈ Icc a b, ‖F t - F a‖ ≤ C * (t - a)) :
    ‖(∫ t in a..b, F t) - (b - a) • F a‖ ≤ C * (b - a) ^ 2 := by
  have heq : (∫ t in a..b, (F t - F a)) = (∫ t in a..b, F t) - (b - a) • F a := by
    rw [intervalIntegral.integral_sub hInt intervalIntegrable_const, intervalIntegral.integral_const]
  rw [← heq]
  have hbound : ∀ t ∈ uIoc a b, ‖F t - F a‖ ≤ C * (b - a) := by
    rw [uIoc_of_le hab]
    intro t ht
    exact (hLip t ⟨le_of_lt ht.1, ht.2⟩).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hC)
  calc
    ‖∫ t in a..b, (F t - F a)‖ ≤ (C * (b - a)) * |b - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = C * (b - a) ^ 2 := by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; ring

end CompositionalNetwork
