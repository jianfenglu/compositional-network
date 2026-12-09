import CompositionalNetwork.CLT.WeightedResponseKernel
import CompositionalNetwork.CLT.SamplingGridForcing

/-! Exact finite superposition of weighted kernels from the true linear response. -/
namespace CompositionalNetwork
open MeasureTheory

variable {A E H : Type*}
variable [MeasurableSpace A]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- Equation (230) follows before any estimates, even when the response
forcing and readout share the same random label. The incoming subset
is chosen by the caller (a prefix or a strict suffix). -/
theorem weightedResponse_error_eq_double_sum
    (L : ℕ+) (I : Finset (Fin L)) (ν : Fin L → Measure A) [∀ i, IsProbabilityMeasure (ν i)]
    (R : Fin L → A → E →L[ℝ] H) (M : ℝ)
    (hR : ∀ i v, AEStronglyMeasurable (fun a => R i a v) (ν i))
    (hM : ∀ i a, ‖R i a‖ ≤ M)
    (w : Fin L → A → E) (a : Fin L → A) :
    let input := (Real.sqrt (L.val:ℝ))⁻¹ • (∑ j, w j (a j))
    (L.val:ℝ)⁻¹ •
      (∑ i ∈ I, (R i (a i)-averagedWeightedReadout (ν i) (R i) M (hR i) (hM i)) input) =
    (((L.val:ℝ)⁻¹)*(Real.sqrt (L.val:ℝ))⁻¹) •
      (∑ i ∈ I, ∑ j, twoCenteredWeightedKernel (ν i) (R i) M (hR i) (hM i) (w j) (a i) (a j)) := by
  intro input
  simp only [input,map_smul,map_sum,twoCenteredWeightedKernel, ← Finset.smul_sum,smul_smul]

end CompositionalNetwork
