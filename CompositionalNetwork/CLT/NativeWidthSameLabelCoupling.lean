import CompositionalNetwork.CLT.CoupledWeakPerturbation

/-! Width-dependent same-label weak coupling, no auxiliary probability
space or independence assertion on the two compared outputs. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter TopologicalSpace
open scoped Topology ENNReal

variable {E : Type*} [PseudoMetricSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
variable {A : ℕ → Type*} [∀ n, MeasurableSpace (A n)]

/-- Map a sampled label vector under the exact reference probability. -/
noncomputable def sameLabelProbability {B : Type*} [MeasurableSpace B]
    (m : Measure B) [IsProbabilityMeasure m] (f : B → E) (hf : Measurable f) :
    ProbabilityMeasure E :=
  ⟨Measure.map f m,Measure.isProbabilityMeasure_map hf.aemeasurable⟩

/-- Push the two observables jointly under the exact same changing
initialization law. Convergence in probability of their distance
transfers the already identified weak limit of the reference. -/
theorem weak_sameLabel_pair_of_distance_tail
    (m : ∀ n, Measure (A n)) [∀ n, IsProbabilityMeasure (m n)]
    (R U : ∀ n, A n → E) (hR : ∀ n, Measurable (R n)) (hU : ∀ n, Measurable (U n))
    (ν : ProbabilityMeasure E)
    (hWeak : Tendsto (fun n => sameLabelProbability (m n) (R n) (hR n)) atTop (𝓝 ν))
    (hTail : ∀ δ > (0 : ℝ), Tendsto (fun n => m n {a | δ ≤ dist (R n a) (U n a)}) atTop (𝓝 0)) :
    Tendsto (fun n => sameLabelProbability (m n) (U n) (hU n)) atTop (𝓝 ν) := by
  let W (n : ℕ) := fun a => (R n a,U n a)
  have hW (n : ℕ) : Measurable (W n) := (hR n).prodMk (hU n)
  let P (n : ℕ) : ProbabilityMeasure (E × E) :=
    ⟨Measure.map (W n) (m n),Measure.isProbabilityMeasure_map (hW n).aemeasurable⟩
  have hLeft (n : ℕ) : (P n).map measurable_fst.aemeasurable =
      sameLabelProbability (m n) (R n) (hR n) := by
    apply Subtype.ext
    change Measure.map Prod.fst (Measure.map (W n) (m n)) = _
    exact Measure.map_map measurable_fst (hW n)
  have hRight (n : ℕ) : (P n).map measurable_snd.aemeasurable =
      sameLabelProbability (m n) (U n) (hU n) := by
    apply Subtype.ext
    change Measure.map Prod.snd (Measure.map (W n) (m n)) = _
    exact Measure.map_map measurable_snd (hW n)
  have hCL (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun n => (P n : Measure (E × E)) {x | δ ≤ dist x.1 x.2}) atTop (𝓝 0) := by
    apply (hTail δ hδ).congr
    intro n
    change m n {a | δ ≤ dist (R n a) (U n a)} =
      Measure.map (W n) (m n) {x | δ ≤ dist x.1 x.2}
    rw [Measure.map_apply (hW n)
      (isClosed_le continuous_const (continuous_fst.dist continuous_snd)).measurableSet]
    rfl
  simpa only [hRight] using weak_marginal_perturbation P ν (by simpa only [hLeft] using hWeak) hCL

end CompositionalNetwork.CLT
