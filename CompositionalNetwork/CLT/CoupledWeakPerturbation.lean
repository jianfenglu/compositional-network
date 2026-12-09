import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Slutsky for varying coupled probability laws, as required when the width
changes the product initialization space. -/
namespace CompositionalNetwork
open Filter Metric MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

variable {E : Type*} [PseudoMetricSpace E]
  [MeasurableSpace E] [BorelSpace E]

theorem levyDist_marginals_le_of_bad_mass
    (P : ProbabilityMeasure (E × E)) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : (P : Measure (E × E)) {z | δ ≤ dist z.1 z.2} ≤ ENNReal.ofReal δ) :
    dist (LevyProkhorov.ofMeasure (P.map measurable_fst.aemeasurable))
      (LevyProkhorov.ofMeasure (P.map measurable_snd.aemeasurable)) ≤ δ := by
  rw [LevyProkhorov.dist_probabilityMeasure_def]
  apply levyProkhorovDist_le_of_forall_le _ _ hδ
  intro ε B hε hB
  change Measure.map Prod.fst (P : Measure (E × E)) B ≤
    Measure.map Prod.snd (P : Measure (E × E)) (thickening ε B) + ENNReal.ofReal ε
  rw [Measure.map_apply measurable_fst hB, Measure.map_apply measurable_snd
    isOpen_thickening.measurableSet]
  calc
    (P : Measure (E × E)) (Prod.fst ⁻¹' B) ≤
        (P : Measure (E × E)) ((Prod.snd ⁻¹' thickening ε B) ∪ {z | δ ≤ dist z.1 z.2}) := by
      apply measure_mono
      intro z hz
      by_cases hb : δ ≤ dist z.1 z.2
      · exact Or.inr hb
      · exact Or.inl (mem_thickening_iff.mpr
          ⟨z.1, hz, by rw [dist_comm]; exact (lt_of_not_ge hb).trans hε⟩)
    _ ≤ (P : Measure (E × E)) (Prod.snd ⁻¹' thickening ε B) +
          (P : Measure (E × E)) {z | δ ≤ dist z.1 z.2} := measure_union_le _ _
    _ ≤ _ := add_le_add_right (h.trans (ENNReal.ofReal_le_ofReal hε.le)) _

theorem weak_marginal_perturbation [SeparableSpace E]
    (P : ℕ → ProbabilityMeasure (E × E)) (ν : ProbabilityMeasure E)
    (hleft : Tendsto (fun n => (P n).map measurable_fst.aemeasurable) atTop (𝓝 ν))
    (hclose : ∀ δ > (0 : ℝ), Tendsto
      (fun n => (P n : Measure (E × E)) {z | δ ≤ dist z.1 z.2}) atTop (𝓝 0)) :
    Tendsto (fun n => (P n).map measurable_snd.aemeasurable) atTop (𝓝 ν) := by
  let H := LevyProkhorov.probabilityMeasureHomeomorph (Ω := E)
  have hleft' : Tendsto
      (fun n => H ((P n).map measurable_fst.aemeasurable)) atTop (𝓝 (H ν)) :=
    (H.continuous.continuousAt (x:=ν)).tendsto.comp hleft
  have hright' : Tendsto
      (fun n => H ((P n).map measurable_snd.aemeasurable)) atTop (𝓝 (H ν)) := by
    rw [Metric.tendsto_nhds] at hleft' ⊢
    intro ε hε
    have hδ : 0 < ε / 2 := half_pos hε
    have hbad := (hclose (ε / 2) hδ).eventually_lt_const (ENNReal.ofReal_pos.mpr hδ)
    filter_upwards [hbad,hleft' (ε / 2) hδ] with n hn hnear
    have hpair := levyDist_marginals_le_of_bad_mass (P n) hδ.le hn.le
    calc
      dist (H ((P n).map measurable_snd.aemeasurable)) (H ν) ≤
          dist (H ((P n).map measurable_snd.aemeasurable))
            (H ((P n).map measurable_fst.aemeasurable)) +
          dist (H ((P n).map measurable_fst.aemeasurable)) (H ν) := dist_triangle _ _ _
      _ < ε := by
        rw [dist_comm (H ((P n).map measurable_snd.aemeasurable))]
        change dist (LevyProkhorov.ofMeasure ((P n).map measurable_fst.aemeasurable))
          (LevyProkhorov.ofMeasure ((P n).map measurable_snd.aemeasurable)) + _ < ε
        linarith
  exact (H.symm.continuous.continuousAt (x:=H ν)).tendsto.comp hright' |>.congr'
    (Eventually.of_forall fun _ => H.symm_apply_apply _)

/-- Continuous response to the forcing law followed by Slutsky on the width-dependent
coupling. The marginal identity and comparison probability come from Lemma 4.4. -/
theorem weak_response_of_coupling [SeparableSpace E]
    {W : Type*} [TopologicalSpace W] [MeasurableSpace W] [OpensMeasurableSpace W]
    (Q : ℕ → ProbabilityMeasure W) (ν : ProbabilityMeasure W) (hQ : Tendsto Q atTop (𝓝 ν))
    {R : W → E} (hR : Continuous R) (P : ℕ → ProbabilityMeasure (E × E))
    (hleft : ∀ n, (P n).map measurable_fst.aemeasurable =
      (Q n).map hR.measurable.aemeasurable)
    (hclose : ∀ δ > (0 : ℝ), Tendsto
      (fun n => (P n : Measure (E × E)) {z | δ ≤ dist z.1 z.2}) atTop (𝓝 0)) :
    Tendsto (fun n => (P n).map measurable_snd.aemeasurable) atTop
      (𝓝 (ν.map hR.measurable.aemeasurable)) := by
  apply weak_marginal_perturbation P _ ?_ hclose
  simpa only [hleft] using
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous Q ν hQ hR

end CompositionalNetwork

