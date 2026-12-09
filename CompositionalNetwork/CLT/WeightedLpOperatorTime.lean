import CompositionalNetwork.CLT.WeightedLpTemporalEstimate

/-! Product-rule secant for an L² row with true a.e. pointwise matrices. -/
namespace CompositionalNetwork
open MeasureTheory Filter

variable {D U H : Type*} [MeasurableSpace D]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {ρ : Measure D}

/-- No continuity of arbitrary L² representatives, no bounded pointwise
trajectory, and no fictitious evaluation map are needed. -/
theorem norm_lp_operator_apply_sub_le
    (f f' : Lp H 2 ρ) (g g' : Lp U 2 ρ)
    (J J' : D → U →L[ℝ] H)
    (hF : f =ᵐ[ρ] fun x => J x (g x))
    (hF' : f' =ᵐ[ρ] fun x => J' x (g' x))
    {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hB : ∀ᵐ x ∂ρ, ‖J x‖ ≤ M)
    (hΔ : ∀ᵐ x ∂ρ, ‖J x-J' x‖ ≤ C) :
    ‖f-f'‖ ≤ M*‖g-g'‖+C*‖g'‖ := by
  apply norm_lp_le_two_weighted_norms _ _ _ hM hC
  filter_upwards [hF,hF',hB,hΔ,Lp.coeFn_sub f f',Lp.coeFn_sub g g'] with x hx hx' hB₀ hD hf hg
  simp only [hf,hg,Pi.sub_apply,hx,hx']
  apply (norm_sub_le_norm_sub_add_norm_sub _ (J x (g' x)) _).trans
  rw [← map_sub,← ContinuousLinearMap.sub_apply]
  exact add_le_add (((J x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hB₀ (norm_nonneg _)))
    (((J x-J' x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _)))

end CompositionalNetwork
