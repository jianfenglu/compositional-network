import CompositionalNetwork.CLT.InitializedSamplingMaximalMoment

/-! Centering in the raw data Hilbert space gives a true uniformly bounded
maximal moment for each retained data point in (217)–(218). -/
namespace CompositionalNetwork
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal

variable {Θ H : Type*}
variable [NormedAddCommGroup Θ] [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- For an actual raw data profile, vector centering suffices to give one
constant for the eighth moment of the full path supremum. -/
theorem raw_samplingProfile_maximal_eighth {T : ℝ} (hT : 0 ≤ T)
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (F : Icc (0:ℝ) T → Depth → Θ → H)
    {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hB : ∀ t s a, ‖F t s a‖ ≤ M)
    (h0 : ∀ t s, (∫ a, F t s a ∂depthMarginal μ₀ s) = 0)
    (hLip : ∀ (t u : Icc (0:ℝ) T) (s r : Depth) a b,
      ‖F t s a-F u r b‖ ≤ C*(|(t:ℝ)-(u:ℝ)|+|(s:ℝ)-(r:ℝ)|+dist a b)) :
    ∃ (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2)),
        ∀ L : ℕ+,
      (∫⁻ a, ENNReal.ofReal (‖initializedSamplingPath hT L F hF a‖^8)
        ∂independentInitializationLaw L μ₀) ≤
        ENNReal.ofReal (30^8*(4*(hilbertEvenMomentConstant 4*(M^8+(C*T)^8))/
          (1-(4:ℝ)*(2⁻¹)^4/(7/8:ℝ)^8))) := by
  have hF := continuous_samplingProfile_of_modulus F hC hLip
  have hFc (t : Icc (0:ℝ) T) (s : Depth) : Continuous (F t s) :=
    hF.comp ((continuous_const (y:=(t,s))).prodMk continuous_id)
  have hI (t : Icc (0:ℝ) T) (s : Depth) : Integrable (F t s) (depthMarginal μ₀ s) :=
    Integrable.of_bound (hFc t s).aestronglyMeasurable M (Eventually.of_forall (hB t s))
  refine ⟨hF,fun L => lintegral_pow_eight_norm_initializedSamplingPath_le hT μ₀ F hF
    hM hC hB hFc ?_ (fun t u s a => by simpa using hLip t u s s a a) L⟩
  intro t s k
  have hh := (innerSL ℝ k).integral_comp_comm (hI t s)
  rw [h0, map_zero] at hh
  simpa only [innerSL_apply_apply,real_inner_comm k] using hh

end CompositionalNetwork
