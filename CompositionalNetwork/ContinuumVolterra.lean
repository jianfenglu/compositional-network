module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite-horizon Volterra contraction

A causal operator with the integral Lipschitz bound from Appendix A.1
has a unique fixed point in continuous functions with values in a complete
normed space. The proof keeps the full horizon and uses the factorial
gain of the iterates, rather than a small-horizon restriction.
-/

namespace CompositionalNetwork

open Set MeasureTheory Filter Function
open scoped NNReal Topology Nat

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

/-- Clamp the ambient integration variable into the actual time interval.
Inside the integral limits it is the identity after coercion. -/
def continuumTimeClamp {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : Icc (0 : ℝ) T :=
  ⟨max 0 (min T t), le_max_left _ _, max_le hT (min_le_left _ _)⟩

theorem continuous_continuumTimeClamp {T : ℝ} (hT : 0 ≤ T) :
    Continuous (continuumTimeClamp hT) :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

theorem coe_continuumTimeClamp {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc (0 : ℝ) T) :
    (continuumTimeClamp hT t : ℝ) = t :=
  (max_eq_right (le_min hT ht.1)).trans (min_eq_right ht.2)

omit [CompleteSpace E] in
/-- Volterra estimate implies one absolute factorial gain per iterate. -/
theorem norm_volterra_iterate_apply_le
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (F : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E))
    (hF : ∀ (f g : C(Icc (0 : ℝ) T, E)) (t : Icc (0 : ℝ) T),
      ‖F f t - F g t‖ ≤ C * (∫ r in 0..(t : ℝ),
        ‖f (continuumTimeClamp hT r) - g (continuumTimeClamp hT r)‖))
    (n : ℕ) (f g : C(Icc (0 : ℝ) T, E)) (t : Icc (0 : ℝ) T) :
    ‖F^[n] f t - F^[n] g t‖ ≤ ((C * (t : ℝ)) ^ n / (n ! : ℝ)) * ‖f - g‖ := by
  induction n generalizing t with
  | zero =>
    simpa only [iterate_zero_apply, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul] using
      ContinuousMap.norm_coe_le_norm (f - g) t
  | succ n ih =>
    simp only [iterate_succ_apply']
    refine (hF _ _ _).trans ?_
    let u (r : ℝ) := ‖F^[n] f (continuumTimeClamp hT r) - F^[n] g (continuumTimeClamp hT r)‖
    let c : ℝ := C ^ n / (n ! : ℝ) * ‖f - g‖
    let w (r : ℝ) := c * r ^ n
    have hIu : IntervalIntegrable u volume 0 (t : ℝ) :=
      (((F^[n] f).continuous.comp (continuous_continuumTimeClamp hT)).sub
        ((F^[n] g).continuous.comp (continuous_continuumTimeClamp hT))).norm.intervalIntegrable _ _
    have hIw : IntervalIntegrable w volume 0 (t : ℝ) :=
      (continuous_const.mul (continuous_id.pow n)).intervalIntegrable _ _
    have hPoint (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (t : ℝ)) : u r ≤ w r := by
      have hRT : r ∈ Icc (0 : ℝ) T := ⟨hr.1, hr.2.trans t.property.2⟩
      have hi := ih (continuumTimeClamp hT r)
      rw [coe_continuumTimeClamp hT hRT] at hi
      apply hi.trans_eq
      dsimp only [w, c]
      rw [mul_pow]
      ring
    have hb := intervalIntegral.integral_mono_on (μ := volume) t.property.1 hIu hIw hPoint
    refine (mul_le_mul_of_nonneg_left hb hC).trans_eq ?_
    unfold w c
    rw [intervalIntegral.integral_const_mul, integral_pow]
    rw [zero_pow (by omega), sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_pow]
    have hn : (n ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hn' : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- A continuous path-valued causal map with the integral Lipschitz
bound has one fixed point on any finite horizon. -/
theorem existsUnique_fixedPoint_of_volterra
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (F : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E))
    (hF : ∀ (f g : C(Icc (0 : ℝ) T, E)) (t : Icc (0 : ℝ) T),
      ‖F f t - F g t‖ ≤ C * (∫ r in 0..(t : ℝ),
        ‖f (continuumTimeClamp hT r) - g (continuumTimeClamp hT r)‖)) :
    ∃! f, F f = f := by
  have hLim := (Real.summable_pow_div_factorial (C * T)).tendsto_atTop_zero
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hLim).2 (1 / 2 : ℝ) (by norm_num)).exists
  let K : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hK : ContractingWith K F^[n] := by
    refine ⟨NNReal.coe_lt_one.mp (by change (1 / 2 : ℝ) < 1; norm_num), LipschitzWith.of_dist_le_mul ?_⟩
    intro f g
    simp only [dist_eq_norm]
    apply (ContinuousMap.norm_le _ (mul_nonneg (by exact K.coe_nonneg) (norm_nonneg (f - g)))).mpr
    intro t
    change ‖F^[n] f t - F^[n] g t‖ ≤ (1 / 2 : ℝ) * ‖f - g‖
    refine (norm_volterra_iterate_apply_le hT hC F hF n f g t).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hC t.property.1)
      (mul_le_mul_of_nonneg_left t.property.2 hC) n) (Nat.cast_nonneg _)).trans hn.le
  let f := hK.fixedPoint F^[n]
  have hf : IsFixedPt F f := hK.isFixedPt_fixedPoint_iterate
  refine ⟨f, hf, ?_⟩
  intro g hg
  exact hK.fixedPoint_unique ((show IsFixedPt F g from hg).iterate n)

end CompositionalNetwork
