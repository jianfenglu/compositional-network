import CompositionalNetwork.CLT.WeightedResponseMomentTransfer
import CompositionalNetwork.Continuum

/-! The fixed-time bound literally under the original varying-depth
initialization law, with arbitrary incoming prefix/strict suffix. -/

namespace CompositionalNetwork
open MeasureTheory

variable {Θ E H : Type*} [NormedAddCommGroup Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [SecondCountableTopology Θ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- The weighted response error for an exact input forcing path. The
averaged operator integrates the first label against the original law. -/
noncomputable def weightedCenteredResponseError
    (L : ℕ+) (I : Finset (Fin L))
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (R : Fin L → Θ → E →L[ℝ] H) (M : ℝ)
    (hR : ∀ i v, Continuous (fun a => R i a v))
    (hB : ∀ i a, ‖R i a‖ ≤ M)
    (W : (Fin L → Θ) → E) (a : Fin L → Θ) : H :=
  (L.val:ℝ)⁻¹ • ∑ i ∈ I,
    (R i (a i)-averagedWeightedReadout (depthMarginal μ₀ (layerDepth L i)) (R i) M
      (fun v => (hR i v).aestronglyMeasurable) (hB i)) (W a)

/-- The physical weight reuses every corresponding initialization label
under the exact product of original depth marginals. -/
theorem weightedResponse_fourthMoment_initializedLaw
    (L : ℕ+) (I : Finset (Fin L))
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (R : Fin L → Θ → E →L[ℝ] H) {M W : ℝ}
    (hM : 0 ≤ M) (hW : 0 ≤ W)
    (hR : ∀ i v, Continuous (fun a => R i a v))
    (hB : ∀ i a, ‖R i a‖ ≤ M)
    (w : Fin L → Θ → E)
    (hC : ∀ j, Continuous (w j)) (hBW : ∀ j b, ‖w j b‖ ≤ W)
    (hI : ∀ j, Integrable (w j) (depthMarginal μ₀ (layerDepth L j)))
    (h₀ : ∀ j, (∫ b, w j b ∂depthMarginal μ₀ (layerDepth L j)) = 0) :
    (∫ a, ‖weightedCenteredResponseError L I μ₀ R M hR hB
      (fun b => (Real.sqrt (L.val:ℝ))⁻¹ • ∑ j, w j (b j)) a‖^4 ∂independentInitializationLaw L μ₀) ≤
      (4:ℝ)^8*(2*M*W)^4/((L.val:ℝ)^2) := by
  obtain ⟨n,hn⟩ := L
  cases n with
  | zero => omega
  | succ n =>
    exact weightedResponse_fourthMoment_of_centeredColumns I
      (fun j => depthMarginal μ₀ (layerDepth ⟨n+1,hn⟩ j)) R hM hW hR hB
      w hC hBW hI h₀

end CompositionalNetwork
