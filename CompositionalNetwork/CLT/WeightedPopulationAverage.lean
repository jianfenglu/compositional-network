import CompositionalNetwork.CLT.WeightedResponseKernel
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! Identify a population Hilbert readout with its pointwise coefficient
average. The proof uses continuous Hilbert pairings, not evaluation on L². -/

namespace CompositionalNetwork
open MeasureTheory
open scoped InnerProductSpace

variable {A D H : Type*} [MeasurableSpace A] [MeasurableSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ν : Measure A} {ρ : Measure D} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

/-- A Bochner integral of L² classes has the literal population
pointwise readout whenever the given physical kernel admits Fubini
against every Hilbert test. The pointwise a.e. representatives may each
be chosen with their own exceptional set at a fixed label. -/
theorem integral_weightedLp_eq_of_pointwise
    (R : A → Lp H 2 ρ) (b : Lp H 2 ρ) (K : A → D → H)
    (hR : Integrable R ν)
    (hpoint : ∀ a, R a =ᵐ[ρ] K a)
    (hb : b =ᵐ[ρ] fun x => ∫ a, K a x ∂ν)
    (hrow : ∀ᵐ x ∂ρ, Integrable (fun a => K a x) ν)
    (hFub : ∀ u : Lp H 2 ρ,
      Integrable (fun ax : A×D => ⟪u ax.2,K ax.1 ax.2⟫_ℝ) (ν.prod ρ)) :
    (∫ a, R a ∂ν) = b := by
  apply ext_inner_left ℝ
  intro u
  rw [← integral_inner hR u, L2.inner_def]
  calc
    (∫ a, ⟪u,R a⟫_ℝ ∂ν) = ∫ a, ∫ x, ⟪u x,K a x⟫_ℝ ∂ρ ∂ν := by
      apply integral_congr_ae
      filter_upwards with a
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hpoint a] with x hx
      rw [hx]
    _ = ∫ x, ∫ a, ⟪u x,K a x⟫_ℝ ∂ν ∂ρ :=
      integral_integral_swap (hFub u)
    _ = ∫ x, ⟪u x,b x⟫_ℝ ∂ρ := by
      apply integral_congr_ae
      filter_upwards [hb,hrow] with x hx hr
      rw [hx,integral_inner hr]

end CompositionalNetwork
