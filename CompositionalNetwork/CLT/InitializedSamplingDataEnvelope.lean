import CompositionalNetwork.CLT.SamplingPathDataEnvelope
import CompositionalNetwork.CLT.NativeSamplingPath
import CompositionalNetwork.CLT.SamplingPhysicalRectangle

/-! Parameterized-data extension of the raw maximum in C.9. -/
namespace CompositionalNetwork
open MeasureTheory Set Filter
open scoped ENNReal

variable {α Θ H : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
variable [NormedAddCommGroup Θ] [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The exact data field indexed by genuine initialized layer labels. -/
noncomputable def initializedSamplingDataField {T : ℝ} (hT : 0 ≤ T) (L : ℕ+)
    (F : Icc (0:ℝ) T → Depth → Θ → α → H)
    (a : Fin L → Θ) (x : α) (q : SamplingSquare) : H :=
  initializedSamplingField L (fun t s b => F t s b x) (samplingPhysicalTime hT q.1) q.2 a

omit [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [MeasurableSpace Θ]
  [BorelSpace Θ] [SecondCountableTopology Θ] in
/-- Real physical-time evaluation is bounded by the very same countable
maximum used to pass to the population integral. This covers T=0. -/
theorem initializedSamplingDataField_eval_le {T : ℝ} (hT : 0 ≤ T) (L : ℕ+)
    (F : Icc (0:ℝ) T → Depth → Θ → α → H)
    (a : Fin L → Θ) (x : α)
    (hFx : Continuous (fun y : (Icc (0:ℝ) T × Depth) × Θ => F y.1.1 y.1.2 y.2 x))
    (t : Icc (0:ℝ) T) (s : Depth) :
    ENNReal.ofReal ‖initializedSamplingField L (fun t s b => F t s b x) t s a‖ ≤
      rawSamplingDataEnvelope (initializedSamplingDataField hT L F) a x := by
  let q : SamplingSquare := (samplingNormalizedTime hT t,s)
  have hpath : Continuous (initializedSamplingDataField hT L F a x) :=
    (initializedSamplingPath hT L (fun t s b => F t s b x) hFx a).continuous
  have hb := eval_le_rawSamplingDataEnvelope a x hpath q
  simpa only [q,initializedSamplingDataField,samplingPhysicalTime_normalized] using hb

private theorem continuous_evalPair
    {ι A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (F : A → B → C) (hF : Continuous (fun bx : A × B => F bx.1 bx.2)) (j : ι) :
    Continuous (fun ax : (ι → A) × B => F (ax.1 j) ax.2) := by
  have h : Continuous (fun ax : (ι → A) × B => ((ax.1 j,ax.2) : A × B)) :=
    ((continuous_apply j).comp continuous_fst).prodMk continuous_snd
  simpa only [Function.comp_apply] using hF.comp h

/-- Genuine joint measurability of every point evaluation in the raw
population envelope, under a continuous data–label profile. -/
theorem measurable_initializedSamplingDataField_eval {T : ℝ} (hT : 0 ≤ T) (L : ℕ+)
    (F : Icc (0:ℝ) T → Depth → Θ → α → H)
    (hF : ∀ t s, Continuous (fun bx : Θ × α => F t s bx.1 bx.2))
    (q : SamplingSquare) :
    Measurable (fun ax : (Fin L → Θ) × α =>
      ENNReal.ofReal ‖initializedSamplingDataField hT L F ax.1 ax.2 q‖) := by
  apply ENNReal.continuous_ofReal.measurable.comp
  apply Continuous.measurable
  apply Continuous.norm
  unfold initializedSamplingDataField initializedSamplingField finiteSamplingField
  apply Continuous.const_smul
  apply continuous_finset_sum
  intro j _
  apply Continuous.const_smul
  exact continuous_evalPair (F (samplingPhysicalTime hT q.1) (layerDepth L j))
    (hF (samplingPhysicalTime hT q.1) (layerDepth L j)) j

/-- If the data slices of the raw forcing have path maximum eighth moments
uniformly in almost every data point, the same expected bound holds after
integrating their countable maximal envelopes against the original data law. -/
theorem lintegral_lintegral_initializedSamplingDataEnvelope_pow_eight_le
    {T : ℝ} (hT : 0 ≤ T) (L : ℕ+)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    (ρ : Measure α) [IsProbabilityMeasure ρ]
    (F : Icc (0:ℝ) T → Depth → Θ → α → H)
    (hF : ∀ t s, Continuous (fun bx : Θ × α => F t s bx.1 bx.2))
    {B : ℝ}
    (hB : ∀ᵐ x ∂ρ,
      ∃ hFx : Continuous (fun y : (Icc (0:ℝ) T × Depth) × Θ => F y.1.1 y.1.2 y.2 x),
        (∫⁻ a, ENNReal.ofReal (‖initializedSamplingPath hT L
          (fun t s b => F t s b x) hFx a‖^8) ∂independentInitializationLaw L μ₀)
          ≤ ENNReal.ofReal B) :
    let A := rawSamplingDataEnvelope (initializedSamplingDataField hT L F)
    Measurable (fun a => ∫⁻ x, (A a x)^8 ∂ρ) ∧
    (∫⁻ a, ∫⁻ x, (A a x)^8 ∂ρ ∂independentInitializationLaw L μ₀) ≤ ENNReal.ofReal B := by
  apply lintegral_lintegral_rawSamplingDataEnvelope_pow_eight_le
  · exact fun n i => measurable_initializedSamplingDataField_eval hT L F hF (samplingGridPoint n i)
  · filter_upwards [hB] with x hx
    obtain ⟨hFx,hx⟩ := hx
    refine (lintegral_mono fun a => ?_).trans hx
    let Ξ := initializedSamplingPath hT L (fun t s b => F t s b x) hFx a
    have hm : rawSamplingDataEnvelope (initializedSamplingDataField hT L F) a x ≤
        ENNReal.ofReal ‖Ξ‖ := by
      apply iSup_le
      intro n
      apply iSup_le
      intro i
      exact ENNReal.ofReal_le_ofReal (ContinuousMap.norm_coe_le_norm Ξ (samplingGridPoint n i))
    rw [ENNReal.ofReal_pow (norm_nonneg _)]
    exact pow_le_pow_left' hm 8

end CompositionalNetwork
