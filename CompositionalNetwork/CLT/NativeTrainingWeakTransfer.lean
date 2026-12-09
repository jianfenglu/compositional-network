import CompositionalNetwork.CLT.PhysicalResponseGaussianReadout
import CompositionalNetwork.CLT.NativeTrainingJointPathLaw
import CompositionalNetwork.CLT.NativePredictionPathLaw
import CompositionalNetwork.CLT.NativeWidthSameLabelCoupling
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! The exact same-label weak transfer in Theorem 4.5. The C.12
state/supremum error estimate is an explicit input so that the analytical
comparison and this law assembly are independently checkable. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter TopologicalSpace PhysicalResponseModel
open scoped Topology ENNReal NNReal

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] [ProperSpace Θ]
  {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
  {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
  (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
  {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
  (N : NativeFluctuationFamily T ρ hρ V φ (hReg.smooth.of_le (by decide)) z p)

noncomputable abbrev NativeStateRectangles (T : ℝ) (ρ : Measure (X × Z)) :=
  C((Icc (0:ℝ) T) × Depth,ForwardDataHilbert ρ) ×
    C((Icc (0:ℝ) T) × Depth,AdjointDataHilbert ρ)

noncomputable abbrev NativeForcingRectangle (T : ℝ) (ρ : Measure (X × Z)) :=
  C((Icc (0:ℝ) T) × Depth,SamplingProfileSpace ρ)

local instance : MeasurableSpace (NativeStateRectangles T ρ) := borel _
local instance : BorelSpace (NativeStateRectangles T ρ) := ⟨rfl⟩
local instance : MeasurableSpace (NativeForcingRectangle T ρ) := borel _
local instance : BorelSpace (NativeForcingRectangle T ρ) := ⟨rfl⟩
local instance : MeasurableSpace (ResponsePath T (ForwardDataHilbert ρ)) := borel _
local instance : BorelSpace (ResponsePath T (ForwardDataHilbert ρ)) := ⟨rfl⟩
local instance : SecondCountableTopology (ForwardDataHilbert ρ) := forwardDataHilbert_secondCountable ρ
local instance : SecondCountableTopology (AdjointDataHilbert ρ) := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  infer_instance

/-- Simultaneous forward/adjoint path law from one original initialization. -/
noncomputable def nativeTrainingStateRectanglesLaw (L : ℕ+) :
    ProbabilityMeasure (NativeStateRectangles T ρ) :=
  ⟨Measure.map (fun a => (nativeTrainingForwardPath hρ h hReg N L a,
      nativeTrainingAdjointPath hρ h hReg N L a)) (independentInitializationLaw L μ₀),
    Measure.isProbabilityMeasure_map
      (continuous_nativeTrainingStatePaths_initialLabels hρ h hReg N L).measurable.aemeasurable⟩

private noncomputable def terminalFromStateRectangles (g : NativeStateRectangles T ρ) :
    ResponsePath T (ForwardDataHilbert ρ) :=
  g.1.comp ⟨fun t => (t,responseDepthOne),continuous_id.prodMk continuous_const⟩

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X]
  [InnerProductSpace ℝ Z] [CompleteSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [IsProbabilityMeasure ρ] in
private theorem continuous_terminalFromStateRectangles :
    Continuous (terminalFromStateRectangles (T:=T) (ρ:=ρ)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_snd.prodMk continuous_const))

private theorem nativeTraining_stateRectanglesLaw_map_terminal (L : ℕ+) :
    (nativeTrainingStateRectanglesLaw hρ h hReg N L).map
      continuous_terminalFromStateRectangles.measurable.aemeasurable =
      nativeTerminalPredictionPathLaw hρ h hReg N L := by
  apply Subtype.ext
  change Measure.map (terminalFromStateRectangles (T:=T) (ρ:=ρ))
    (Measure.map (fun a => (nativeTrainingForwardPath hρ h hReg N L a,
      nativeTrainingAdjointPath hρ h hReg N L a)) (independentInitializationLaw L μ₀)) = _
  rw [Measure.map_map continuous_terminalFromStateRectangles.measurable
    (continuous_nativeTrainingStatePaths_initialLabels hρ h hReg N L).measurable]
  congr 1
  funext a
  apply ContinuousMap.ext
  intro t
  exact nativeTrainingForwardPath_depthOne_eq_terminal hρ h hReg N L a t

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 1500000 in
/-- Weak convergence of the original jointly trained paths and their
terminal forward marginal, once the same-label C.12 error tends to zero.
One may use the C.12 joint error with its additional nonnegative parameter
term as the pointwise envelope B. -/
theorem nativeTrainingFunctionalCLT_of_sameLabel_error
    (m : PhysicalResponseModel T ρ φ μ₀ μ z p) (hT : 0 ≤ T)
    (F : Icc (0:ℝ) T → Depth → Θ → SamplingProfileSpace ρ)
    (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    (ν : ProbabilityMeasure (NativeForcingRectangle T ρ))
    (hQ : Tendsto (fun n => initializedPhysicalSamplingPathProbability hT μ₀ F hF (samplingWidth n))
      atTop (𝓝 ν))
    (B : ∀ n, (Fin (samplingWidth n) → Θ) → ℝ≥0∞)
    (hB : ∀ n a (t : Icc (0:ℝ) T) (s : Depth), let L := samplingWidth n
      let w := initializedPhysicalSamplingPath hT L F hF a
      let g := m.stateRectanglesOfSamplingCLM hT w
      ENNReal.ofReal
        (‖nativeTrainingForwardPath hρ h hReg N L a (t,s)-g.1 (t,s)‖ +
         ‖nativeTrainingAdjointPath hρ h hReg N L a (t,s)-g.2 (t,s)‖) ≤ B n a)
    (hTail : ∀ ε > (0:ℝ), Tendsto
      (fun n => independentInitializationLaw (samplingWidth n) μ₀ {a | ENNReal.ofReal ε ≤ B n a})
      atTop (𝓝 0)) :
    Tendsto (fun n => nativeTrainingStateRectanglesLaw hρ h hReg N (samplingWidth n)) atTop
      (𝓝 (ν.map (m.stateRectanglesOfSamplingCLM hT).continuous.measurable.aemeasurable)) ∧
    Tendsto (fun n => nativeTerminalPredictionPathLaw hρ h hReg N (samplingWidth n)) atTop
      (𝓝 (ν.map (m.terminalForwardOfSamplingCLM hT).continuous.measurable.aemeasurable)) := by
  let L := samplingWidth
  let X₀ (n : ℕ) := Fin (L n) → Θ
  let W := NativeForcingRectangle T ρ
  let E := NativeStateRectangles T ρ
  let g : W →L[ℝ] E := m.stateRectanglesOfSamplingCLM hT
  let f (n : ℕ) : X₀ n → W := initializedPhysicalSamplingPath hT (L n) F hF
  let R (n : ℕ) (a : X₀ n) : E := g (f n a)
  let U (n : ℕ) (a : X₀ n) : E :=
    (nativeTrainingForwardPath hρ h hReg N (L n) a,
      nativeTrainingAdjointPath hρ h hReg N (L n) a)
  let M (n : ℕ) := independentInitializationLaw (L n) μ₀
  letI : ∀ n, IsProbabilityMeasure (M n) := fun n => by dsimp [M]; infer_instance
  have hf (n : ℕ) : Continuous (f n) := continuous_initializedPhysicalSamplingPath hT (L n) F hF
  have hR (n : ℕ) : Measurable (R n) := (g.continuous.comp (hf n)).measurable
  have hU (n : ℕ) : Measurable (U n) :=
    (continuous_nativeTrainingStatePaths_initialLabels hρ h hReg N (L n)).measurable
  have hRl (n : ℕ) : (initializedPhysicalSamplingPathProbability hT μ₀ F hF (L n)).map
      g.continuous.measurable.aemeasurable =
      sameLabelProbability (M n) (R n) (hR n) := by
    apply Subtype.ext
    exact Measure.map_map g.continuous.measurable (hf n).measurable
  have hWeak : Tendsto (fun n => sameLabelProbability (M n) (R n) (hR n)) atTop
      (𝓝 (ν.map g.continuous.measurable.aemeasurable)) := by
    exact (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hQ g.continuous).congr hRl
  have hdist (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun n => M n {a | δ ≤ dist (R n a) (U n a)}) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hTail (δ/2) (half_pos hδ))
      (fun _ => zero_le _)
    intro n
    apply measure_mono
    intro a ha
    change δ ≤ dist (R n a) (U n a) at ha
    by_contra hn
    have hlt : B n a < ENNReal.ofReal (δ/2) := lt_of_not_ge hn
    have hSum (t : Icc (0:ℝ) T) (s : Depth) :
        ‖(U n a).1 (t,s)-(R n a).1 (t,s)‖ + ‖(U n a).2 (t,s)-(R n a).2 (t,s)‖ ≤ δ/2 :=
      ((ENNReal.ofReal_lt_ofReal_iff (half_pos hδ)).mp ((hB n a t s).trans_lt hlt)).le
    have hD : dist (R n a) (U n a) ≤ δ/2 := by
      rw [dist_comm,dist_eq_norm]
      change max ‖(U n a).1-(R n a).1‖ ‖(U n a).2-(R n a).2‖ ≤ δ/2
      apply max_le
      · apply (ContinuousMap.norm_le _ (half_pos hδ).le).2
        rintro ⟨t,s⟩
        exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hSum t s)
      · apply (ContinuousMap.norm_le _ (half_pos hδ).le).2
        rintro ⟨t,s⟩
        exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hSum t s)
    exact (not_lt_of_ge (ha.trans hD)) (half_lt_self hδ)
  have hStates : Tendsto (fun n => nativeTrainingStateRectanglesLaw hρ h hReg N (L n)) atTop
      (𝓝 (ν.map g.continuous.measurable.aemeasurable)) :=
    weak_sameLabel_pair_of_distance_tail M R U hR hU _ hWeak hdist
  refine ⟨hStates,?_⟩
  have hTweak := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hStates
    (continuous_terminalFromStateRectangles (T:=T) (ρ:=ρ))
  simp only [nativeTraining_stateRectanglesLaw_map_terminal] at hTweak
  have ht :
      (ν.map g.continuous.measurable.aemeasurable).map
        continuous_terminalFromStateRectangles.measurable.aemeasurable =
          ν.map (m.terminalForwardOfSamplingCLM hT).continuous.measurable.aemeasurable := by
    apply Subtype.ext
    change Measure.map (terminalFromStateRectangles (T:=T) (ρ:=ρ))
      (Measure.map (g : W → E) (ν : Measure W)) = _
    rw [Measure.map_map continuous_terminalFromStateRectangles.measurable g.continuous.measurable]; rfl
  rwa [ht] at hTweak

end CompositionalNetwork.CLT
