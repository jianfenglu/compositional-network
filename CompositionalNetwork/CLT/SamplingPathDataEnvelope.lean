import CompositionalNetwork.CLT.CountableSamplingEnvelope
import CompositionalNetwork.CLT.DyadicGridChaining

/-! The data-integrated forcing envelope (Appendix C.9). -/
namespace CompositionalNetwork
open MeasureTheory Filter Topology
open scoped ENNReal

/-- Countable evaluations on the very same raw field used by the grid ODE. -/
noncomputable def rawSamplingDataEnvelope
    {Ω α H : Type*} [NormedAddCommGroup H] (A : Ω → α → SamplingSquare → H)
    (w : Ω) (x : α) : ℝ≥0∞ :=
  ⨆ n, ⨆ i : samplingGrid n, ENNReal.ofReal ‖A w x (samplingGridPoint n i)‖

/-- Continuity of a single raw forcing path suffices to dominate every
evaluation by the measurable countable envelope. -/
theorem eval_le_rawSamplingDataEnvelope
    {Ω α H : Type*} [NormedAddCommGroup H] {A : Ω → α → SamplingSquare → H}
    (w : Ω) (x : α) (hA : Continuous (A w x)) (q : SamplingSquare) :
    ENNReal.ofReal ‖A w x q‖ ≤ rawSamplingDataEnvelope A w x := by
  have hround : Tendsto (fun n => samplingRound n q) atTop (𝓝 q) :=
    by simpa using samplingRound_tendsto 0 q
  have hLim := (ENNReal.continuous_ofReal.comp hA.norm).continuousAt.tendsto.comp hround
  apply le_of_tendsto' hLim
  intro n
  exact le_iSup_of_le n (le_iSup_of_le (dyadicRoundIndex n q.1,dyadicRoundIndex n q.2) le_rfl)

/-- Joint measurability of the actual evaluation probes supplies a genuine
jointly measurable maximal field. A separate per-point path moment may
then be integrated over the data by Fubini, with no added dependence on L. -/
theorem measurable_rawSamplingDataEnvelope
    {Ω α H : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [NormedAddCommGroup H]
    {A : Ω → α → SamplingSquare → H}
    (hA : ∀ n i, Measurable (fun wx : Ω × α =>
      ENNReal.ofReal ‖A wx.1 wx.2 (samplingGridPoint n i)‖)) :
    Measurable (Function.uncurry (rawSamplingDataEnvelope A)) := by
  letI (n : ℕ) : Fintype (samplingGrid n) := by unfold samplingGrid; infer_instance
  have hv (n : ℕ) : Measurable (fun wx : Ω × α => ⨆ i : samplingGrid n,
      ENNReal.ofReal ‖A wx.1 wx.2 (samplingGridPoint n i)‖) := Measurable.iSup (hA n)
  exact Measurable.iSup hv

/-- Appendix C.9 Fubini step in explicit raw envelope form. -/
theorem lintegral_lintegral_rawSamplingDataEnvelope_pow_eight_le
    {Ω α H : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [NormedAddCommGroup H]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Measure α) [IsProbabilityMeasure ρ]
    {A : Ω → α → SamplingSquare → H}
    (hA : ∀ n i, Measurable (fun wx : Ω × α =>
      ENNReal.ofReal ‖A wx.1 wx.2 (samplingGridPoint n i)‖))
    {B : ℝ≥0∞}
    (hB : ∀ᵐ x ∂ρ, (∫⁻ w, (rawSamplingDataEnvelope A w x)^8 ∂P) ≤ B) :
    Measurable (fun w => ∫⁻ x, (rawSamplingDataEnvelope A w x)^8 ∂ρ) ∧
    (∫⁻ w, ∫⁻ x, (rawSamplingDataEnvelope A w x)^8 ∂ρ ∂P) ≤ B := by
  have hm := (measurable_rawSamplingDataEnvelope hA).pow_const 8
  refine ⟨Measurable.lintegral_prod_right' hm,?_⟩
  rw [lintegral_lintegral_swap hm.aemeasurable]
  exact (lintegral_mono_ae hB).trans_eq (by simp)

end CompositionalNetwork
