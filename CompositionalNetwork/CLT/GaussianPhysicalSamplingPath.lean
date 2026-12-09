import CompositionalNetwork.CLT.GaussianIndependentColumns
import CompositionalNetwork.CLT.SamplingPhysicalRectangle
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Literal same-label Hilbert forcing columns on the physical rectangle
and Gaussianity for arbitrary continuous linear readouts of the weak law. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace

variable {Θ H : Type*}
  [NormedAddCommGroup Θ] [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : ℝ}

omit [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] [CompleteSpace H] in
private theorem continuous_physicalSamplingColumn_uncurry
    (L : ℕ+) (i : Fin L) (F : Icc (0:ℝ) T → Depth → Θ → H)
    (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2)) :
    Continuous (fun ax : Θ × (Icc (0:ℝ) T × Depth) =>
      forcingWeight L i ax.2.2 • F ax.2.1 (layerDepth L i) ax.1) := by
  apply ((continuous_forcingWeight L i).comp
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).smul
  exact hF.comp (((continuous_fst.comp continuous_snd).prodMk
    (continuous_const (y := layerDepth L i))).prodMk continuous_fst)

/-- The literal single original initialization label, as a continuous
whole forward-and-adjoint forcing column with no square-root factor yet. -/
noncomputable def physicalSamplingColumn
    (L : ℕ+) (i : Fin L) (F : Icc (0:ℝ) T → Depth → Θ → H)
    (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    (a : Θ) : C((Icc (0:ℝ) T) × Depth,H) :=
  ⟨fun x => forcingWeight L i x.2 • F x.1 (layerDepth L i) a,
    (continuous_physicalSamplingColumn_uncurry L i F hF).comp (continuous_const.prodMk continuous_id)⟩

omit [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] [CompleteSpace H] in
theorem continuous_physicalSamplingColumn
    (L : ℕ+) (i : Fin L) (F : Icc (0:ℝ) T → Depth → Θ → H)
    (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2)) :
    Continuous (physicalSamplingColumn L i F hF) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_physicalSamplingColumn_uncurry L i F hF)

omit [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] [CompleteSpace H] in
theorem norm_physicalSamplingColumn_le
    (L : ℕ+) (i : Fin L) (F : Icc (0:ℝ) T → Depth → Θ → H)
    (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ t s a, ‖F t s a‖ ≤ M) (a : Θ) :
    ‖physicalSamplingColumn L i F hF a‖ ≤ M := by
  apply (ContinuousMap.norm_le _ hM).2
  intro x
  change ‖forcingWeight L i x.2 • F x.1 (layerDepth L i) a‖ ≤ M
  rw [norm_smul,Real.norm_of_nonneg (forcingWeight_nonneg L i x.2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (forcingWeight_le_one L i x.2)).trans (hB _ _ _)

omit [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] [CompleteSpace H] in
theorem initializedPhysicalSamplingPath_eq_sum_column
    (hT : 0 ≤ T) (L : ℕ+) (F : Icc (0:ℝ) T → Depth → Θ → H)
    (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    (a : Fin L → Θ) :
    initializedPhysicalSamplingPath hT L F hF a =
      (Real.sqrt (L.val:ℝ))⁻¹ • ∑ i, physicalSamplingColumn L i F hF (a i) := by
  ext x
  rw [initializedPhysicalSamplingPath_apply]
  simp only [initializedSamplingField,finiteSamplingField,ContinuousMap.smul_apply,ContinuousMap.sum_apply]
  rfl

set_option maxSynthPendingDepth 3 in
/-- Static one-depth centering passes to the entire column Bochner
mean, by testing exact evaluations, not by asserting independence of
different times or forward/adjoint components. -/
theorem integral_physicalSamplingColumn_eq_zero
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (L : ℕ+) (i : Fin L) (F : Icc (0:ℝ) T → Depth → Θ → H)
    (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ t s a, ‖F t s a‖ ≤ M)
    (hCenter : ∀ t s v, (∫ a, ⟪F t s a,v⟫_ℝ ∂depthMarginal μ₀ s) = 0) :
    (∫ a, physicalSamplingColumn L i F hF a ∂depthMarginal μ₀ (layerDepth L i)) = 0 := by
  let U := C((Icc (0:ℝ) T) × Depth,H)
  let m := depthMarginal μ₀ (layerDepth L i)
  let col := physicalSamplingColumn L i F hF
  have hCol : Integrable col m := Integrable.of_bound
    (continuous_physicalSamplingColumn L i F hF).aestronglyMeasurable M
      (Eventually.of_forall (norm_physicalSamplingColumn_le L i F hF hM hB))
  apply ContinuousMap.ext
  intro x
  let ev : U →L[ℝ] H := ContinuousMap.evalCLM ℝ x
  change ev (∫ a, col a ∂m) = 0
  rw [← ev.integral_comp_comm hCol]
  change (∫ a, forcingWeight L i x.2 • F x.1 (layerDepth L i) a ∂m) = 0
  rw [integral_smul]
  suffices h : (∫ a, F x.1 (layerDepth L i) a ∂m) = 0 by rw [h,smul_zero]
  have hFx : Continuous (F x.1 (layerDepth L i)) :=
    hF.comp (continuous_const.prodMk continuous_id :
      Continuous (fun a : Θ => ((x.1,layerDepth L i),a)))
  have hFi : Integrable (F x.1 (layerDepth L i)) m :=
    Integrable.of_bound hFx.aestronglyMeasurable M (Eventually.of_forall (hB _ _))
  apply integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _ hFi
  intro v
  calc
    _ = ∫ a, ⟪F x.1 (layerDepth L i) a,v⟫_ℝ ∂m :=
      integral_congr_ae (Eventually.of_forall fun a => real_inner_comm _ _)
    _ = 0 := hCenter _ _ _

set_option maxSynthPendingDepth 3 in
/-- Every continuous linear functional of the genuine full joint
physical forcing limit has centered Gaussian characteristic. -/
theorem physicalSamplingPath_centeredGaussianDual_of_tendsto
    [MeasurableSpace C((Icc (0:ℝ) T) × Depth,H)]
    [BorelSpace C((Icc (0:ℝ) T) × Depth,H)]
    (hT : 0 ≤ T) (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (F : Icc (0:ℝ) T → Depth → Θ → H)
    (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ t s a, ‖F t s a‖ ≤ M)
    (hCenter : ∀ t s v, (∫ a, ⟪F t s a,v⟫_ℝ ∂depthMarginal μ₀ s) = 0)
    (ν : ProbabilityMeasure C((Icc (0:ℝ) T) × Depth,H))
    (hν : Tendsto (fun n => initializedPhysicalSamplingPathProbability hT μ₀ F hF (samplingWidth n))
      atTop (𝓝 ν)) :
    CenteredGaussianDualCharacteristic (ν : Measure C((Icc (0:ℝ) T) × Depth,H)) := by
  let C (L : ℕ+) (i : Fin L) := physicalSamplingColumn L i F hF
  refine centeredGaussianDual_of_nativeIndependentColumns μ₀ C
    (fun L i => continuous_physicalSamplingColumn L i F hF) M hM
    (fun L i a => norm_physicalSamplingColumn_le L i F hF hM hB a) ?_ _ ν hν ?_
  · intro L i l
    let m := depthMarginal μ₀ (layerDepth L i)
    have hCi : Integrable (C L i) m := Integrable.of_bound
      (continuous_physicalSamplingColumn L i F hF).aestronglyMeasurable M
      (Eventually.of_forall (norm_physicalSamplingColumn_le L i F hF hM hB))
    rw [l.integral_comp_comm hCi, integral_physicalSamplingColumn_eq_zero μ₀ L i F hF hM hB hCenter,
      map_zero]
  · intro n
    change Measure.map (initializedPhysicalSamplingPath hT (samplingWidth n) F hF)
        (independentInitializationLaw (samplingWidth n) μ₀) = _
    congr 1
    funext a
    exact initializedPhysicalSamplingPath_eq_sum_column hT (samplingWidth n) F hF a

end CompositionalNetwork.CLT
