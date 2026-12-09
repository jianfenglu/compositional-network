import CompositionalNetwork.CLT.WeightedCompactTimeMesh

/-! No growing mesh is needed once the true response family is tight in
the required time topology. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter
open scoped ENNReal Topology

theorem exists_finite_time_net {τ : Type*} [MetricSpace τ] [CompactSpace τ]
    {δ : ℝ} (hd : 0 < δ) : ∃ N : Finset τ, ∀ t : τ, ∃ u ∈ N, dist t u < δ := by
  have hUniv : IsCompact (Set.univ : Set τ) := isCompact_univ
  obtain ⟨B,_,hB,hcov⟩ := hUniv.finite_cover_balls hd
  refine ⟨hB.toFinset,?_⟩
  intro t
  have ht := hcov (mem_univ t)
  obtain ⟨u,htu⟩ := mem_iUnion.1 ht
  obtain ⟨huB,hdist⟩ := mem_iUnion.1 htu
  exact ⟨u,hB.mem_toFinset.2 huB,hdist⟩

/-- The native depth process tends to zero in probability from uniform
node bounds and one compact-response time modulus. The exceptional event
is used once, not multiplied by the number of nodes. -/
theorem tendsto_weightedEnvelope_of_timeMesh
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {τ H : Type*} [MetricSpace τ] [CompactSpace τ] [NormedAddCommGroup H]
    (P : ∀ n, Measure (Ω n)) (V : ∀ n, Ω n → τ → Fin (n+2) → H)
    (C : ℝ → ℕ → ℝ≥0∞)
    (hNode : ∀ ε > 0, ∀ n t i, P n {a | ε/2 ≤ ‖V n a t i‖} ≤ C ε n)
    (hNodeRate : ∀ ε > 0, ∀ m : ℕ,
      Tendsto (fun n => (m:ℝ≥0∞)*((n+2:ℕ):ℝ≥0∞)*C ε n) atTop (𝓝 0))
    (hGood : ∀ ε > 0, ∀ η > 0, ∃ δ > 0, ∃ G : ∀ n, Set (Ω n),
      (∀ n, P n (G n)ᶜ ≤ η) ∧
      (∀ n a, a ∈ G n → ∀ t u : τ, dist t u < δ →
        ∀ i, ‖V n a t i-V n a u i‖ < ε/2))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P n {a | ∃ t i, ε ≤ ‖V n a t i‖}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro b hb
  obtain ⟨η,hη,hηb⟩ := exists_between hb
  obtain ⟨δ,hδ,G,hGc,hG⟩ := hGood ε hε η hη
  obtain ⟨N,hN⟩ := exists_finite_time_net (τ:=τ) hδ
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (hNodeRate ε hε N.card) (b-η) (tsub_pos_of_lt hηb)]
    with n hn
  have hh := weightedDepthEnvelope_measure_le_of_mesh (P n) (V n) (G n) N hN
    (fun a ha t u ht => hG n a ha t u ht) (fun u _ i => hNode ε hε n u i)
  rw [Fintype.card_fin] at hh
  apply hh.trans
  exact (add_le_add (hGc n) hn).trans_eq (add_tsub_cancel_of_le hηb.le)

end CompositionalNetwork.CLT
