import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! A countable data-point maximal envelope, integrated before expectation. -/
namespace CompositionalNetwork
open MeasureTheory Filter
open scoped ENNReal

/-- Countably many evaluation probes give a measurable random integrated
envelope. Pointwise in the data, a maximal moment yields a uniform bound
for the expectation of the integrated envelope, without interchanging a
supremum with an integral in the wrong direction. -/
theorem lintegral_countableSamplingEnvelope_le
    {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Countable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Measure α) [IsProbabilityMeasure ρ]
    (f : ι → Ω → α → ℝ≥0∞)
    (hf : ∀ i, Measurable (Function.uncurry (f i)))
    {B : ℝ≥0∞} (hB : ∀ᵐ x ∂ρ, (∫⁻ w, ⨆ i, f i w x ∂P) ≤ B) :
    Measurable (fun w => ∫⁻ x, ⨆ i, f i w x ∂ρ) ∧
    (∫⁻ w, ∫⁻ x, ⨆ i, f i w x ∂ρ ∂P) ≤ B := by
  have hm : Measurable (Function.uncurry (fun w x => ⨆ i, f i w x)) :=
    Measurable.iSup hf
  refine ⟨Measurable.lintegral_prod_right' hm,?_⟩
  rw [lintegral_lintegral_swap hm.aemeasurable]
  exact (lintegral_mono_ae hB).trans_eq (by simp)

end CompositionalNetwork
