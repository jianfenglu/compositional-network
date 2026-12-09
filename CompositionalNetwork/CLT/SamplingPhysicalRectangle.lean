import CompositionalNetwork.CLT.ActualSamplingFunctionalCLT

/-! Transport the normalized-rectangle forcing law to the literal physical
training-time interval used in Proposition 4.1, with a harmless zero-horizon
convention. -/
namespace CompositionalNetwork
open MeasureTheory Set Filter
open scoped InnerProductSpace

/-- The normalized coordinate associated with a physical time. -/
noncomputable def samplingNormalizedTime {T : ℝ} (hT : 0 ≤ T) (t : Icc (0:ℝ) T) :
    unitInterval :=
  if h : T = 0 then 0 else
    ⟨(t:ℝ)/T, div_nonneg t.property.1 hT,
      (div_le_one (lt_of_le_of_ne hT (Ne.symm h))).2 t.property.2⟩

theorem continuous_samplingNormalizedTime {T : ℝ} (hT : 0 ≤ T) :
    Continuous (samplingNormalizedTime hT) := by
  by_cases h : T = 0
  · have hh : samplingNormalizedTime hT = fun _ => 0 := by
      funext t
      exact dif_pos h
    rw [hh]
    exact continuous_const
  · have hh : samplingNormalizedTime hT = fun t : Icc (0:ℝ) T =>
        (⟨(t:ℝ)/T, div_nonneg t.property.1 hT,
          (div_le_one (lt_of_le_of_ne hT (Ne.symm h))).2 t.property.2⟩ : unitInterval) := by
      funext t
      exact dif_neg h
    rw [hh]
    exact (continuous_subtype_val.div_const _).subtype_mk _

theorem samplingPhysicalTime_normalized {T : ℝ} (hT : 0 ≤ T) (t : Icc (0:ℝ) T) :
    samplingPhysicalTime hT (samplingNormalizedTime hT t) = t := by
  apply Subtype.ext
  by_cases h : T = 0
  · simp only [samplingPhysicalTime,h,zero_mul]
    exact le_antisymm t.property.1 (h ▸ t.property.2)
  · simp only [samplingNormalizedTime,dif_neg h,samplingPhysicalTime]
    field_simp

theorem samplingNormalizedTime_physical {T : ℝ} (hT : 0 < T) (t : unitInterval) :
    samplingNormalizedTime hT.le (samplingPhysicalTime hT.le t) = t := by
  apply Subtype.ext
  simp only [samplingNormalizedTime,dif_neg hT.ne',samplingPhysicalTime]
  field_simp

/-- For the stated manuscript horizon T>0 this is an actual homeomorphism,
not a shrinking or approximation of the time domain. -/
noncomputable def samplingTimeHomeomorph {T : ℝ} (hT : 0 < T) :
    unitInterval ≃ₜ Icc (0:ℝ) T where
  toFun := samplingPhysicalTime hT.le
  invFun := samplingNormalizedTime hT.le
  left_inv := samplingNormalizedTime_physical hT
  right_inv := samplingPhysicalTime_normalized hT.le
  continuous_toFun := continuous_samplingPhysicalTime hT.le
  continuous_invFun := continuous_samplingNormalizedTime hT.le

/-- Change only the time parameter of an already continuous path. -/
noncomputable def samplingPathAtPhysicalTime {H : Type*} [TopologicalSpace H]
    {T : ℝ} (hT : 0 ≤ T) (f : C(SamplingSquare,H)) :
    C((Icc (0:ℝ) T) × Depth,H) :=
  f.comp ⟨fun x => (samplingNormalizedTime hT x.1,x.2),
    ((continuous_samplingNormalizedTime hT).comp continuous_fst).prodMk continuous_snd⟩

theorem continuous_samplingPathAtPhysicalTime {H : Type*} [TopologicalSpace H]
    {T : ℝ} (hT : 0 ≤ T) : Continuous (samplingPathAtPhysicalTime (H:=H) hT) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp (continuous_fst.prodMk
    (((continuous_samplingNormalizedTime hT).comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)))

variable {Θ H : Type*} [NormedAddCommGroup Θ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The literal solution-indexed path of (39) in physical coordinates. -/
noncomputable def initializedPhysicalSamplingPath {T : ℝ} (hT : 0 ≤ T) (L : ℕ+)
    (F : Icc (0:ℝ) T → Depth → Θ → H)
    (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    (a : Fin L → Θ) : C((Icc (0:ℝ) T) × Depth,H) :=
  samplingPathAtPhysicalTime hT (initializedSamplingPath hT L F hF a)

theorem initializedPhysicalSamplingPath_apply {T : ℝ} (hT : 0 ≤ T) (L : ℕ+)
    (F : Icc (0:ℝ) T → Depth → Θ → H)
    (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    (a : Fin L → Θ) (t : Icc (0:ℝ) T) (s : Depth) :
    initializedPhysicalSamplingPath hT L F hF a (t,s) = initializedSamplingField L F t s a := by
  change initializedSamplingField L F
    (samplingPhysicalTime hT (samplingNormalizedTime hT t)) s a = _
  rw [samplingPhysicalTime_normalized]

theorem continuous_initializedPhysicalSamplingPath {T : ℝ} (hT : 0 ≤ T) (L : ℕ+)
    (F : Icc (0:ℝ) T → Depth → Θ → H)
    (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2)) :
    Continuous (initializedPhysicalSamplingPath hT L F hF) :=
  (continuous_samplingPathAtPhysicalTime hT).comp (continuous_initializedSamplingPath hT L F hF)

variable [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable [MeasurableSpace C(SamplingSquare,H)] [BorelSpace C(SamplingSquare,H)]

/-- The exact finite law on the physical rectangle. -/
noncomputable def initializedPhysicalSamplingPathProbability {T : ℝ} (hT : 0 ≤ T)
    [MeasurableSpace C((Icc (0:ℝ) T) × Depth,H)]
    [BorelSpace C((Icc (0:ℝ) T) × Depth,H)]
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (F : Icc (0:ℝ) T → Depth → Θ → H)
    (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    (L : ℕ+) : ProbabilityMeasure C((Icc (0:ℝ) T) × Depth,H) :=
  ⟨_, Measure.isProbabilityMeasure_map
      ((continuous_initializedPhysicalSamplingPath hT L F hF).measurable.aemeasurable
        (μ := independentInitializationLaw L μ₀))⟩

/-- The continuous mapping theorem on the precise physical rectangle.
Both prelimit and limit use the same deterministic reparameterization. -/
theorem initializedPhysicalSamplingPath_tendsto {T : ℝ} (hT : 0 ≤ T)
    [MeasurableSpace C((Icc (0:ℝ) T) × Depth,H)]
    [BorelSpace C((Icc (0:ℝ) T) × Depth,H)]
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (F : Icc (0:ℝ) T → Depth → Θ → H)
    (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    (Q : ProbabilityMeasure C(SamplingSquare,H))
    (hQ : Tendsto (fun n => initializedSamplingPathProbability hT μ₀ F hF (samplingWidth n))
      atTop (nhds Q)) :
    Tendsto (fun n => initializedPhysicalSamplingPathProbability hT μ₀ F hF (samplingWidth n))
      atTop (nhds (Q.map (continuous_samplingPathAtPhysicalTime hT).measurable.aemeasurable)) := by
  apply (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hQ
    (continuous_samplingPathAtPhysicalTime hT)).congr
  intro n
  apply Subtype.ext
  exact Measure.map_map (continuous_samplingPathAtPhysicalTime hT).measurable
    (continuous_initializedSamplingPath hT (samplingWidth n) F hF).measurable

end CompositionalNetwork
