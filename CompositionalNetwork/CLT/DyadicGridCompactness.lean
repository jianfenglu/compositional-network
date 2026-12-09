import CompositionalNetwork.CLT.DyadicGridEdges

/-! Compact sets in the uniform path space from ordinary dyadic edge decay
and independent compact constraints at the recorded grid points. -/
namespace CompositionalNetwork
open Set Filter

variable {H : Type*} [MetricSpace H]

/-- The path constraints used for the tightness argument. -/
def samplingGridCompactSet (A r : ℝ) (K : ∀ n, samplingGrid n → Set H) :
    Set C(SamplingSquare,H) :=
  {f | (∀ n (e : samplingGridEdge n),
      dist (f (samplingGridEdgeEnds n e).1) (f (samplingGridEdgeEnds n e).2) ≤ A*r^n) ∧
    (∀ n (i : samplingGrid n), f (samplingGridPoint n i) ∈ K n i)}

theorem isClosed_samplingGridCompactSet (A r : ℝ) (K : ∀ n, samplingGrid n → Set H)
    (hK : ∀ n i, IsClosed (K n i)) : IsClosed (samplingGridCompactSet A r K) := by
  have eq : samplingGridCompactSet A r K =
      (⋂ n, ⋂ e : samplingGridEdge n, {f : C(SamplingSquare,H) |
        dist (f (samplingGridEdgeEnds n e).1) (f (samplingGridEdgeEnds n e).2) ≤ A*r^n}) ∩
      (⋂ n, ⋂ i : samplingGrid n, {f : C(SamplingSquare,H) |
        f (samplingGridPoint n i) ∈ K n i}) := by
    ext f
    simp [samplingGridCompactSet]
  rw [eq]
  refine (isClosed_iInter fun n => isClosed_iInter fun e => ?_).inter
    (isClosed_iInter fun n => isClosed_iInter fun i => ?_)
  · exact isClosed_le ((continuous_eval_const _).dist (continuous_eval_const _))
      continuous_const
  · exact (hK n i).preimage (continuous_eval_const _)

/-- Compactness is proved directly by finite discretization on one sufficiently
fine grid. It applies to any complete target metric space. -/
theorem isCompact_samplingGridCompactSet [CompleteSpace H]
    {A r : ℝ} (hA : 0 ≤ A) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (K : ∀ n, samplingGrid n → Set H) (hK : ∀ n i, IsCompact (K n i)) :
    IsCompact (samplingGridCompactSet A r K) := by
  classical
  refine TotallyBounded.isCompact_of_isClosed ?_
    (isClosed_samplingGridCompactSet A r K (fun n i => (hK n i).isClosed))
  refine Metric.totallyBounded_of_finite_discretization (fun ε hε => ?_)
  let B := 2*A+2*(2*A*r*(1-r)⁻¹)
  have hlim : Tendsto (fun n : ℕ => B*r^n) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).const_mul B
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).2 (ε/8) (by positivity)).exists
  have hround (f : C(SamplingSquare,H)) (hf : f ∈ samplingGridCompactSet A r K)
      (x : SamplingSquare) : dist (f x) (f (samplingRound n x)) ≤ ε/8 := by
    have hdist := dist_le_of_samplingGrid_edges f.continuous hr₀ hr₁
      (A:=2*A) (fun j i k hik => by
        simpa only [mul_assoc] using dist_le_of_samplingGrid_adjacent_edges f j
          (mul_nonneg hA (pow_nonneg hr₀ j)) (hf.1 j) i k hik)
      n (samplingRound n x) x (dist_samplingRound_le_mesh n x)
    rw [dist_comm]
    apply (hdist.trans ?_).trans hn.le
    dsimp [B]
    rw [pow_succ]
    ring_nf
    exact le_rfl
  letI : Fintype (samplingGrid n) := by unfold samplingGrid; infer_instance
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.1
      (isCompact_iUnion (hK n)).totallyBounded (ε/8) (by positivity)
  have hchoose (f : samplingGridCompactSet A r K) (i : samplingGrid n) :
      ∃ a : t, dist (f.val (samplingGridPoint n i)) a.val < ε/8 := by
    obtain ⟨a, ha, hd⟩ := mem_iUnion₂.1
      (hcover (mem_iUnion.2 ⟨i,f.property.2 n i⟩))
    exact ⟨⟨a,ha⟩,hd⟩
  choose center hcenter using hchoose
  letI : Finite t := ht
  letI : Fintype t := Fintype.ofFinite t
  refine ⟨samplingGrid n → t, inferInstance, center, ?_⟩
  intro f g hfg
  apply lt_of_le_of_lt ((ContinuousMap.dist_le (C:=ε/2) (by positivity)).2 ?_) (by linarith)
  intro x
  let i : samplingGrid n := (dyadicRoundIndex n x.1,dyadicRoundIndex n x.2)
  have hmid : dist (f.val (samplingRound n x)) (g.val (samplingRound n x)) ≤ ε/4 := by
    have ha : center f i = center g i := congrFun hfg i
    have hf := hcenter f i
    have hg := hcenter g i
    rw [← ha] at hg
    change dist (f.val (samplingRound n x)) _ < _ at hf
    change dist (g.val (samplingRound n x)) _ < _ at hg
    linarith only [hf,hg,dist_triangle_right (f.val (samplingRound n x))
      (g.val (samplingRound n x)) (center f i).val]
  linarith only [hround f.val f.property x, hround g.val g.property x, hmid,
    dist_triangle4_right (f.val x) (g.val x) (f.val (samplingRound n x)) (g.val (samplingRound n x))]

end CompositionalNetwork
