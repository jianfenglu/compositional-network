import CompositionalNetwork.CLT.InitializedSamplingDataEnvelope
import CompositionalNetwork.CLT.ActualRawSamplingMaximalMoment
import CompositionalNetwork.CLT.NativeFluctuationFamily
import CompositionalNetwork.CLT.FluctuationForwardStability
import CompositionalNetwork.CLT.FluctuationAdjointStability

/-! Actual population forcing envelopes in C.9 (218). -/
namespace CompositionalNetwork
open MeasureTheory Set Filter
open scoped ENNReal NNReal

variable {X Z Θ : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] [ProperSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable [MeasurableSpace (Z →L[ℝ] Z)] [BorelSpace (Z →L[ℝ] Z)]
  [SecondCountableTopology (Z →L[ℝ] Z)]

/-- One measurable data envelope for each exact raw forcing, on each
original data marginal, with the actual expected eighth integral bound.
The same envelope controls all physical times and all grid indices. -/
theorem actual_rawGridNoise_dataEnvelopes
    {T : ℝ} (hT : 0 ≤ T) {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ]
    (hρ : IsCompact ρ.support) {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀] (hMom : InitialPathMoment μ₀)
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (F : NativeFluctuationFamily T ρ hρ V φ (hReg.smooth.of_le (by decide)) z p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ L : ℕ+,
      ∃ U : (Fin L → Θ) → X → ℝ≥0∞, ∃ W : (Fin L → Θ) → X × Z → ℝ≥0∞,
        Measurable (Function.uncurry U) ∧ Measurable (Function.uncurry W) ∧
        (∫⁻ a, ∫⁻ x, (U a x)^8 ∂(ρ.map Prod.fst) ∂independentInitializationLaw L μ₀) ≤ ENNReal.ofReal B ∧
        (∫⁻ a, ∫⁻ xy, (W a xy)^8 ∂ρ ∂independentInitializationLaw L μ₀) ≤ ENNReal.ofReal B ∧
        (∀ x ∈ (ρ.map Prod.fst).support, ∀ a t, t ∈ Icc (0:ℝ) T → ∀ i : Fin (L.val+1),
          ENNReal.ofReal ‖forwardRawGridNoise L φ (μ t) (z t) (F.auxVector L t a) i x‖ ≤ U a x) ∧
        (∀ xy ∈ ρ.support, ∀ a t, t ∈ Icc (0:ℝ) T → ∀ i : Fin (L.val+1),
          ENNReal.ofReal ‖adjointRawGridNoise L φ (μ t) (z t) (p t) (F.auxVector L t a) i xy.1 xy.2‖ ≤ W a xy) := by
  let ρX := ρ.map Prod.fst
  letI : IsProbabilityMeasure ρX := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  obtain ⟨B,hB,hXZ,hPZ⟩ :=
    actual_rawSamplingPath_maximal_eighth hT hρ hReg hMom h F.aux F.aux_init F.aux_ode
  obtain ⟨_,_,hGc,_⟩ := h.sampling_characteristic_moduli hT hρ hReg hMom F.aux F.aux_init F.aux_ode
  let Xf (t : Icc (0:ℝ) T) (s : Depth) := forwardSamplingProfile φ (μ t) (z t) (F.aux t) s
  let Pf (t : Icc (0:ℝ) T) (s : Depth) := adjointSamplingProfile φ (μ t) (z t) (p t) (F.aux t) s
  have hFc (t : Icc (0:ℝ) T) (s : Depth) :
      Continuous (fun bx : Θ × X => Xf t s bx.1 bx.2) ∧
        Continuous (fun bx : Θ × (X × Z) => Pf t s bx.1 bx.2) :=
    actualSamplingProfiles_joint_continuous hReg h t t.property (F.aux t) s (hGc t t.property s).1
  refine ⟨B,hB,?_⟩
  intro L
  let AX := initializedSamplingDataField hT L Xf
  let AP := initializedSamplingDataField hT L Pf
  have hcAX (n : ℕ) (i : samplingGrid n) :
      Measurable (fun ax : (Fin L → Θ) × X => ENNReal.ofReal ‖AX ax.1 ax.2 (samplingGridPoint n i)‖) :=
    measurable_initializedSamplingDataField_eval hT L Xf (fun t s => (hFc t s).1) (samplingGridPoint n i)
  have hcAP (n : ℕ) (i : samplingGrid n) :
      Measurable (fun ax : (Fin L → Θ) × (X × Z) => ENNReal.ofReal ‖AP ax.1 ax.2 (samplingGridPoint n i)‖) :=
    measurable_initializedSamplingDataField_eval hT L Pf (fun t s => (hFc t s).2) (samplingGridPoint n i)
  have hX₁ : ∀ᵐ x ∂ρX, ∃ hFx : Continuous (fun y : (Icc (0:ℝ) T × Depth) × Θ =>
      Xf y.1.1 y.1.2 y.2 x), (∫⁻ a, ENNReal.ofReal (‖initializedSamplingPath hT L
        (fun t s b => Xf t s b x) hFx a‖^8) ∂independentInitializationLaw L μ₀) ≤ ENNReal.ofReal B := by
    filter_upwards [ρX.support_mem_ae] with x hx
    obtain ⟨hc,hcL⟩ := hXZ x hx
    exact ⟨hc,hcL L⟩
  have hP₁ : ∀ᵐ xy ∂ρ, ∃ hFx : Continuous (fun y : (Icc (0:ℝ) T × Depth) × Θ =>
      Pf y.1.1 y.1.2 y.2 xy), (∫⁻ a, ENNReal.ofReal (‖initializedSamplingPath hT L
        (fun t s b => Pf t s b xy) hFx a‖^8) ∂independentInitializationLaw L μ₀) ≤ ENNReal.ofReal B := by
    filter_upwards [ρ.support_mem_ae] with xy hxy
    obtain ⟨hc,hcL⟩ := hPZ xy hxy
    exact ⟨hc,hcL L⟩
  obtain ⟨_,hZX⟩ := lintegral_lintegral_initializedSamplingDataEnvelope_pow_eight_le hT L ρX Xf
    (fun t s => (hFc t s).1) hX₁
  obtain ⟨_,hPX⟩ := lintegral_lintegral_initializedSamplingDataEnvelope_pow_eight_le hT L ρ Pf
    (fun t s => (hFc t s).2) hP₁
  refine ⟨rawSamplingDataEnvelope AX,rawSamplingDataEnvelope AP,
    measurable_rawSamplingDataEnvelope hcAX,measurable_rawSamplingDataEnvelope hcAP,hZX,hPX,?_,?_⟩
  · intro x hx a t ht i
    obtain ⟨hc,_⟩ := hXZ x hx
    exact initializedSamplingDataField_eval_le hT L Xf a x hc ⟨t,ht⟩ ⟨_,llnDepthGrid_mem_unitInterval L i⟩
  · intro xy hxy a t ht i
    obtain ⟨hc,_⟩ := hPZ xy hxy
    exact initializedSamplingDataField_eval_le hT L Pf a xy hc ⟨t,ht⟩ ⟨_,llnDepthGrid_mem_unitInterval L i⟩

end CompositionalNetwork
