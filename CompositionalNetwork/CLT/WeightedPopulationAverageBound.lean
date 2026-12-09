import CompositionalNetwork.CLT.WeightedPopulationAverage

/-! A bounded sampled coefficient admits the original L² population
average even when the physical response itself is only in L². -/

namespace CompositionalNetwork
open MeasureTheory
open scoped InnerProductSpace ENNReal

variable {A D G H : Type*} [MeasurableSpace A] [MeasurableSpace D]
  [NormedAddCommGroup G] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ν : Measure A} {ρ : Measure D} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

theorem integral_weightedLp_eq_of_pointwise_bound
    (R : A → Lp H 2 ρ) (b : Lp H 2 ρ) (K : A → D → H) (g : Lp G 2 ρ)
    (hR : Integrable R ν)
    (hpoint : ∀ a, R a =ᵐ[ρ] K a)
    (hb : b =ᵐ[ρ] fun x => ∫ a, K a x ∂ν)
    (hK : AEStronglyMeasurable (Function.uncurry K) (ν.prod ρ))
    {C : ℝ} (hB : ∀ᵐ y ∂ν.prod ρ, ‖K y.1 y.2‖ ≤ C*‖g y.2‖) :
    (∫ a, R a ∂ν) = b := by
  have hg := (Lp.memLp g).norm
  have hgI := hg.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hKint : Integrable (Function.uncurry K) (ν.prod ρ) := by
    refine ((hgI.const_mul C).comp_snd ν).mono' hK ?_
    exact hB
  apply integral_weightedLp_eq_of_pointwise R b K hR hpoint hb hKint.prod_left_ae
  intro u
  have hu := (Lp.memLp u).norm
  have hgU : Integrable (fun x => ‖u x‖*‖g x‖) ρ := hu.integrable_mul hg
  have hgUC := (hgU.const_mul C).comp_snd ν
  refine hgUC.mono' ((Lp.aestronglyMeasurable u).comp_snd.inner hK) ?_
  filter_upwards [hB] with y hy
  exact ((norm_inner_le_norm (u y.2) (K y.1 y.2)).trans
    (mul_le_mul_of_nonneg_left hy (norm_nonneg _))).trans_eq (by ring)

end CompositionalNetwork
