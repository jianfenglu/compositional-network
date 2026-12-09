import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! A fixed observation-time mesh from genuine response tightness. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory
open scoped ENNReal

/-- Evaluation on a compact set of full response paths has one time
modulus in the actual coefficient target norm. This target may include
the global unweighted sup norm over all canonical continuum labels. -/
theorem compactResponse_uniform_time_modulus {τ E : Type*} [MetricSpace τ] [CompactSpace τ]
    [NormedAddCommGroup E] {K : Set C(τ,E)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f ∈ K, ∀ t u : τ, dist t u < δ → ‖f t-f u‖ < ε := by
  have h : UniformContinuousOn (fun ft : C(τ,E) × τ => ft.1 ft.2)
      (K ×ˢ (Set.univ : Set τ)) :=
    (hK.prod isCompact_univ).uniformContinuousOn_of_continuous continuous_eval.continuousOn
  obtain ⟨δ,hδ,hN⟩ := Metric.uniformContinuousOn_iff.mp h ε hε
  refine ⟨δ,hδ,?_⟩
  intro f hF t u htu
  have hn : dist ((f,t) : C(τ,E) × τ) (f,u) < δ := by
    rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
    exact htu
  have H := hN (f,t) (show (f,t) ∈ K ×ˢ (Set.univ : Set τ) from ⟨hF,mem_univ _⟩)
    (f,u) (show (f,u) ∈ K ×ˢ (Set.univ : Set τ) from ⟨hF,mem_univ _⟩) hn
  simpa only [dist_eq_norm] using H

/-- General finite time-mesh argument using the same honest random paths.
The exceptional event is paid once; the node term involves only the
cardinality of a finite cover of the time interval, independent of width. -/
theorem weightedDepthEnvelope_measure_le_of_mesh
    {Ω τ I H : Type*} [MeasurableSpace Ω] [MetricSpace τ] [CompactSpace τ]
    [Fintype I] [NormedAddCommGroup H]
    (P : Measure Ω) (V : Ω → τ → I → H) (G : Set Ω)
    (N : Finset τ) {δ ε : ℝ}
    (hNet : ∀ t : τ, ∃ u ∈ N, dist t u < δ)
    (hGood : ∀ a ∈ G, ∀ t u : τ, dist t u < δ → ∀ i, ‖V a t i-V a u i‖ < ε/2)
    {C : ℝ≥0∞} (hNode : ∀ u ∈ N, ∀ i, P {a | ε/2 ≤ ‖V a u i‖} ≤ C) :
    P {a | ∃ t i, ε ≤ ‖V a t i‖} ≤ P Gᶜ + (N.card : ℝ≥0∞) * (Fintype.card I : ℝ≥0∞) * C := by
  classical
  let E (u : τ) (i : I) := {a | ε/2 ≤ ‖V a u i‖}
  let B := ⋃ ui : N × I, E ui.1 ui.2
  have hsub : {a | ∃ t i, ε ≤ ‖V a t i‖} ⊆ Gᶜ ∪ B := by
    intro a ha
    obtain ⟨t,i,hi⟩ := ha
    by_cases hga : a ∈ G
    · right
      obtain ⟨u,hu,hut⟩ := hNet t
      have hDiff := hGood a hga t u hut i
      have htri : ‖V a t i‖ ≤ ‖V a t i-V a u i‖+‖V a u i‖ :=
        norm_le_norm_sub_add _ _
      have hnode : a ∈ E u i := by
        change ε/2 ≤ ‖V a u i‖
        linarith only [hDiff,htri,hi]
      exact mem_iUnion.mpr ⟨(⟨u,hu⟩,i),hnode⟩
    · exact Or.inl hga
  have hB : P B ≤ (N.card : ℝ≥0∞) * (Fintype.card I : ℝ≥0∞) * C := by
    apply (measure_iUnion_le fun ui : N×I => E ui.1 ui.2).trans
    calc
      _ ≤ ∑' _ui : N × I, C := ENNReal.tsum_le_tsum (fun ui => hNode ui.1 ui.1.property ui.2)
      _ = _ := by simp [tsum_fintype,Finset.sum_const,nsmul_eq_mul,Nat.cast_mul]
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans (add_le_add le_rfl hB)

end CompositionalNetwork.CLT
