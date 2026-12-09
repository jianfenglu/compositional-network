import CompositionalNetwork.CLT.WeightedSingleLabelForcing
import CompositionalNetwork.CLT.WeightedResponseKernel

/-! The actual centered single-label Bochner path for the response solver. -/
namespace CompositionalNetwork.CLT
open MeasureTheory Set Filter

variable {α E : Type*}
  [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [SecondCountableTopology α]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Curry the physically indexed profile at a fixed source depth. The
same underlying label is kept across the entire training window. -/
noncomputable def weightedLabelTimePath {T : ℝ}
    (f : Icc (0:ℝ) T → α → E)
    (hf : Continuous (fun q : α × Icc (0:ℝ) T => f q.2 q.1))
    (b : α) : ResponsePath T E :=
  ⟨fun t => f t b,hf.comp (continuous_const.prodMk continuous_id)⟩

omit [MeasurableSpace α] [BorelSpace α] [SecondCountableTopology α] [NormedSpace ℝ E]
  [CompleteSpace E] in
theorem continuous_weightedLabelTimePath {T : ℝ}
    (f : Icc (0:ℝ) T → α → E)
    (hf : Continuous (fun q : α × Icc (0:ℝ) T => f q.2 q.1)) :
    Continuous (weightedLabelTimePath f hf) :=
  ContinuousMap.continuous_of_continuous_uncurry _ hf

set_option maxSynthPendingDepth 3 in
/-- A single physical forcing column centered as a whole path, not
merely at one terminal time or when paired with deterministic labels. -/
theorem weightedSingleLabelPath_receipt {T : ℝ} (L : ℕ+) (j : Fin L)
    (ν : Measure α) [IsProbabilityMeasure ν]
    (f : Icc (0:ℝ) T → α → E)
    (hf : Continuous (fun q : α × Icc (0:ℝ) T => f q.2 q.1))
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ t b, ‖f t b‖ ≤ M)
    (h₀ : ∀ t, (∫ b, f t b ∂ν) = 0) :
    let w := fun b => weightedLabelPathLift L j (weightedLabelTimePath f hf b)
    Continuous w ∧ (∀ b, ‖w b‖ ≤ M) ∧ Integrable w ν ∧ (∫ b, w b ∂ν) = 0 := by
  intro w
  have hCont := (weightedLabelPathLift (E:=E) (T:=T) L j).continuous.comp
    (continuous_weightedLabelTimePath f hf)
  have hBN (b : α) : ‖weightedLabelTimePath f hf b‖ ≤ M :=
    (ContinuousMap.norm_le _ hM).mpr (fun t => hB t b)
  have hBn (b : α) : ‖w b‖ ≤ M := (weightedLabelPathLift_norm_le L j _).trans (hBN b)
  refine ⟨hCont,hBn,Integrable.of_bound hCont.aestronglyMeasurable M
    (Eventually.of_forall hBn),?_⟩
  have hI : Integrable (weightedLabelTimePath f hf) ν :=
    Integrable.of_bound (continuous_weightedLabelTimePath f hf).aestronglyMeasurable M
      (Eventually.of_forall hBN)
  exact weightedLabelPathLift_integral_eq_zero L j ν (weightedLabelTimePath f hf) hI h₀

end CompositionalNetwork.CLT
