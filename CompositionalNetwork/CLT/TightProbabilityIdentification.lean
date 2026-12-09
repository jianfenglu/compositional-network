import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Identification of a tight sequence from a separating family of
converging continuous tests in the weak topology. -/
namespace CompositionalNetwork
open MeasureTheory Filter Set
open scoped ENNReal

/-- The full sequence converges, not only a subsequence, once the compact
cluster points share all observables in a measure-determining class. -/
theorem exists_tendsto_probability_of_compact_containment
    {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [T2Space X] [BorelSpace X]
    {J E : Type*} [TopologicalSpace E] [T2Space E]
    (P : ℕ → ProbabilityMeasure X) (obs : J → ProbabilityMeasure X → E) (a : J → E)
    (hTight : ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧
      ∀ n, (P n : Measure X) Kᶜ ≤ ENNReal.ofReal ε)
    (hCont : ∀ j, Continuous (obs j))
    (hID : ∀ Q R, (∀ j, obs j Q = obs j R) → Q = R)
    (hlim : ∀ j, Tendsto (fun n => obs j (P n)) atTop (nhds (a j))) :
    ∃ Q : ProbabilityMeasure X, Tendsto P atTop (nhds Q) ∧ ∀ j, obs j Q = a j := by
  let S : Set (ProbabilityMeasure X) := range P
  have hS : IsTightMeasureSet {((Q : ProbabilityMeasure X) : Measure X) | Q ∈ S} := by
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2
    intro ε hε
    by_cases hε' : ε = ⊤
    · exact ⟨∅,isCompact_empty,fun μ _ => hε' ▸ le_top⟩
    obtain ⟨K,hK,hP⟩ := hTight ε.toReal (ENNReal.toReal_pos hε.ne' hε')
    refine ⟨K,hK,?_⟩
    rintro μ ⟨Q, ⟨n,rfl⟩, rfl⟩
    simpa only [ENNReal.ofReal_toReal hε'] using hP n
  have hCompact := isCompact_closure_of_isTightMeasureSet hS
  have hMem (n : ℕ) : P n ∈ closure S := subset_closure (mem_range_self n)
  obtain ⟨Q,_,hQ⟩ := hCompact.exists_mapClusterPt_of_frequently (Frequently.of_forall (f:=atTop) hMem)
  have hIDs (R : ProbabilityMeasure X) (hR : MapClusterPt R atTop P) (j : J) :
      obs j R = a j := by
    have hc : MapClusterPt (obs j R) atTop (fun n => obs j (P n)) :=
      hR.continuousAt_comp (hCont j).continuousAt
    have hcc : ClusterPt (obs j R) (nhds (a j)) := hc.clusterPt.mono (hlim j)
    by_contra hn
    exact hcc.ne (disjoint_nhds_nhds.2 hn).eq_bot
  refine ⟨Q,?_,hIDs Q hQ⟩
  apply hCompact.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hMem)
  intro R _ hR
  exact hID R Q fun j => (hIDs R hR j).trans (hIDs Q hQ j).symm

end CompositionalNetwork
