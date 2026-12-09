import Mathlib.MeasureTheory.Function.L2Space

/-! A true L² operator time-variation estimate with no pointwise bound
on the response paths themselves. -/
namespace CompositionalNetwork
open MeasureTheory
open scoped ENNReal

variable {D U V H : Type*} [MeasurableSpace D]
  [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedAddCommGroup H]
  {ρ : Measure D}

/-- The sum of two product-rule errors is estimated in the original data
law without injecting a spurious L∞ data assumption. -/
theorem norm_lp_le_two_weighted_norms
    (f : Lp H 2 ρ) (g : Lp U 2 ρ) (h : Lp V 2 ρ) {C K : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hbound : ∀ᵐ x ∂ρ, ‖f x‖ ≤ C*‖g x‖+K*‖h x‖) :
    ‖f‖ ≤ C*‖g‖+K*‖h‖ := by
  let mg := (Lp.memLp g).norm
  let mh := (Lp.memLp h).norm
  let G := mg.toLp (fun x => ‖g x‖)
  let H' := mh.toLp (fun x => ‖h x‖)
  let U' := C • G + K • H'
  have heG : ‖G‖ ≤ ‖g‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [mg.coeFn_toLp] with x hx
    dsimp only [G]
    rw [hx,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have heH : ‖H'‖ ≤ ‖h‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [mh.coeFn_toLp] with x hx
    dsimp only [H']
    rw [hx,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have hb : ‖f‖ ≤ ‖U'‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hbound,mg.coeFn_toLp,mh.coeFn_toLp,Lp.coeFn_add (C • G) (K • H'),
      Lp.coeFn_smul C G,Lp.coeFn_smul K H'] with x hx hg hh ha hc hk
    dsimp only [U']
    rw [ha,Pi.add_apply,hc,hk,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hg,hh,
      Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact hx
  calc
    _ ≤ ‖U'‖ := hb
    _ ≤ ‖C • G‖+‖K • H'‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hC,abs_of_nonneg hK]
      exact add_le_add (mul_le_mul_of_nonneg_left heG hC) (mul_le_mul_of_nonneg_left heH hK)

end CompositionalNetwork
