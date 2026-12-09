import CompositionalNetwork.CLT.WeightedReadoutTimeTransfer
import CompositionalNetwork.CLT.WeightedMeshVanishing

/-! On one actual forcing path, the empirical and population parts have
the same temporal modulus. The number of depth rows does not enlarge it. -/
namespace CompositionalNetwork
open MeasureTheory
open scoped ENNReal

variable {Θ E H : Type*} [NormedAddCommGroup Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]

set_option maxHeartbeats 900000 in
theorem norm_weightedCenteredResponseError_time_diff_le
    (L : ℕ+) (I : Finset (Fin L))
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (R R' : Fin L → Θ → E →L[ℝ] H) (M : ℝ)
    (hR : ∀ i v, Continuous (fun a => R i a v))
    (hR' : ∀ i v, Continuous (fun a => R' i a v))
    (hB : ∀ i a, ‖R i a‖ ≤ M) (hB' : ∀ i a, ‖R' i a‖ ≤ M)
    (W : (Fin L → Θ) → E) (a : Fin L → Θ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hδ : ∀ i b, ‖R i b (W a)-R' i b (W a)‖ ≤ ε) :
    ‖weightedCenteredResponseError L I μ₀ R M hR hB W a -
      weightedCenteredResponseError L I μ₀ R' M hR' hB' W a‖ ≤ 2*ε := by
  let ν (i : Fin L) := depthMarginal μ₀ (layerDepth L i)
  let A (i : Fin L) := averagedWeightedReadout (ν i) (R i) M
    (fun v => (hR i v).aestronglyMeasurable) (hB i)
  let A' (i : Fin L) := averagedWeightedReadout (ν i) (R' i) M
    (fun v => (hR' i v).aestronglyMeasurable) (hB' i)
  let f (i : Fin L) := (R i (a i)-A i) (W a)
  let f' (i : Fin L) := (R' i (a i)-A' i) (W a)
  have hMid (i : Fin L) : ‖A i (W a)-A' i (W a)‖ ≤ ε := by
    have hi : Integrable (fun b => R i b (W a)) (ν i) :=
      Integrable.of_bound (hR i _).aestronglyMeasurable (M*‖W a‖)
        (Filter.Eventually.of_forall fun b =>
          ((R i b).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hB i b) (norm_nonneg _)))
    have hi' : Integrable (fun b => R' i b (W a)) (ν i) :=
      Integrable.of_bound (hR' i _).aestronglyMeasurable (M*‖W a‖)
        (Filter.Eventually.of_forall fun b =>
          ((R' i b).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hB' i b) (norm_nonneg _)))
    dsimp only [A,A']
    rw [averagedWeightedReadout_apply,averagedWeightedReadout_apply,← integral_sub hi hi']
    simpa only [probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ:=ν i) (Filter.Eventually.of_forall (hδ i))
  have hB'' : ∀ i, ‖f i-f' i‖ ≤ 2*ε := by
    intro i
    have he : f i-f' i = (R i (a i) (W a)-R' i (a i) (W a))-(A i (W a)-A' i (W a)) := by
      dsimp only [f,f',ContinuousLinearMap.sub_apply]
      abel
    rw [he]
    exact (norm_sub_le _ _).trans ((add_le_add (hδ i (a i)) (hMid i)).trans_eq (by ring))
  apply norm_finWeightedRow_time_sub_le L.property I f f' (by positivity) (fun i _ => hB'' i)

end CompositionalNetwork
