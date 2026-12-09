import CompositionalNetwork.CLT.DyadicGridProbability

/-! From countable edge and point constraints to tightness of Borel
laws in the uniform topology. No CLT or finite-dimensional law limits are used. -/
namespace CompositionalNetwork
open MeasureTheory Set
open scoped ENNReal

instance (n : ℕ) : Fintype (samplingGrid n) := by unfold samplingGrid; infer_instance

private theorem samplingGrid_card_pos (n : ℕ) : 0 < Fintype.card (samplingGrid n) := by
  haveI : Nonempty (samplingGrid n) := ⟨(0,0)⟩
  exact Fintype.card_pos

/-- Uniform compact containment at all grid evaluation points costs a
single geometric budget, even when the compact sets depend on the point. -/
theorem sampling_bad_point_bound {I : Type*} {Ω : I → Type*}
    [∀ i, MeasurableSpace (Ω i)] {H : Type*} [MetricSpace H]
    (μ : ∀ i, Measure (Ω i)) (U : ∀ i, Ω i → SamplingSquare → H)
    (hpoint : ∀ x : SamplingSquare, ∀ ε : ℝ, 0 < ε →
      ∃ K : Set H, IsCompact K ∧ ∀ i, μ i {a | U i a x ∉ K} ≤ ENNReal.ofReal ε)
    {η : ℝ} (hη : 0 < η) :
    ∃ K : ∀ n, samplingGrid n → Set H, (∀ n j, IsCompact (K n j)) ∧
      ∀ i, μ i (⋃ n, ⋃ j : samplingGrid n, {a | U i a (samplingGridPoint n j) ∉ K n j})
        ≤ ENNReal.ofReal η := by
  classical
  let β (n : ℕ) : ℝ := η/2*(1/2)^n
  let ε (n : ℕ) : ℝ := β n/(Fintype.card (samplingGrid n):ℝ)
  have hcard (n : ℕ) : 0 < (Fintype.card (samplingGrid n):ℝ) := by
    exact_mod_cast samplingGrid_card_pos n
  have hε (n : ℕ) : 0 < ε n := div_pos (by dsimp [β]; positivity) (hcard n)
  choose K hK hprob using fun n (j : samplingGrid n) =>
    hpoint (samplingGridPoint n j) (ε n) (hε n)
  refine ⟨K,hK,fun i => (measure_iUnion_le _).trans ?_⟩
  calc
    _ ≤ ∑' n, ENNReal.ofReal (β n) := by
      apply ENNReal.tsum_le_tsum
      intro n
      apply (measure_iUnion_le _).trans
      calc
        _ ≤ ∑' _j : samplingGrid n, ENNReal.ofReal (ε n) :=
          ENNReal.tsum_le_tsum (fun j => hprob n j i)
        _ = ENNReal.ofReal (β n) := by
          rw [← show (Fintype.card (samplingGrid n):ℝ)*ε n = β n from by
            dsimp [ε]
            field_simp [(hcard n).ne']]
          rw [ENNReal.ofReal_mul (hcard n).le, ENNReal.ofReal_natCast, tsum_fintype]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ENNReal.ofReal η := by
      have hsum : Summable β := (summable_geometric_of_lt_one (show 0 ≤ (1/2:ℝ) by norm_num)
          (show (1/2:ℝ) < 1 by norm_num)).mul_left _
      rw [← ENNReal.ofReal_tsum_of_nonneg (show ∀ n, 0 ≤ β n from fun n => by dsimp [β]; positivity) hsum]
      change ENNReal.ofReal (∑' n : ℕ, η/2*(1/2:ℝ)^n) = _
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      congr 1
      ring

/-- Uniform tightness of a family of true Borel continuous-path laws from
compact one-point tails and the common eighth-moment square-grid bound. -/
theorem continuousPath_compact_containment_of_eighth_edges
    {I : Type*} {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    {H : Type*} [MetricSpace H] [CompleteSpace H]
    [MeasurableSpace C(SamplingSquare,H)] [BorelSpace C(SamplingSquare,H)]
    (μ : ∀ i, Measure (Ω i)) (U : ∀ i, Ω i → C(SamplingSquare,H))
    (hU : ∀ i, Measurable (U i))
    (hpoint : ∀ x : SamplingSquare, ∀ ε : ℝ, 0 < ε →
      ∃ K : Set H, IsCompact K ∧ ∀ i, μ i {a | U i a x ∉ K} ≤ ENNReal.ofReal ε)
    {M : ℝ} (hM : 0 ≤ M)
    (hi : ∀ i n (e : samplingGridEdge n),
      Integrable (fun a => dist (U i a (samplingGridEdgeEnds n e).1)
        (U i a (samplingGridEdgeEnds n e).2)^8) (μ i))
    (h8 : ∀ i n (e : samplingGridEdge n),
      (∫ a, dist (U i a (samplingGridEdgeEnds n e).1)
        (U i a (samplingGridEdgeEnds n e).2)^8 ∂μ i) ≤ M*((2:ℝ)^n)⁻¹^4)
    {η : ℝ} (hη : 0 < η) :
    ∃ K : Set C(SamplingSquare,H), IsCompact K ∧
      ∀ i, (μ i).map (U i) Kᶜ ≤ ENNReal.ofReal η := by
  obtain ⟨A,hA,hprob⟩ := sampling_bad_edge_bound μ (fun i a x => U i a x)
    hM (show 0 < η/2 by positivity) hi h8
  obtain ⟨K,hK,hpointprob⟩ := sampling_bad_point_bound μ (fun i a x => U i a x)
    hpoint (show 0 < η/2 by positivity)
  let D := samplingGridCompactSet A (7/8) K
  have hDc : IsCompact D := isCompact_samplingGridCompactSet hA.le
    (by norm_num) (by norm_num) K hK
  refine ⟨D,hDc,fun i => ?_⟩
  rw [Measure.map_apply (hU i) hDc.isClosed.measurableSet.compl]
  have hsplit : U i ⁻¹' Dᶜ =
      (⋃ n, ⋃ e : samplingGridEdge n, {a | A*(7/8:ℝ)^n <
        dist (U i a (samplingGridEdgeEnds n e).1) (U i a (samplingGridEdgeEnds n e).2)}) ∪
      (⋃ n, ⋃ j : samplingGrid n, {a | U i a (samplingGridPoint n j) ∉ K n j}) := by
    ext a
    simp only [mem_preimage, mem_compl_iff, D, samplingGridCompactSet, mem_setOf_eq,
      not_and_or, not_forall, not_le, mem_union, mem_iUnion]
  rw [hsplit]
  exact (measure_union_le _ _).trans ((add_le_add (hprob i) (hpointprob i)).trans (by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [add_halves]))

end CompositionalNetwork
