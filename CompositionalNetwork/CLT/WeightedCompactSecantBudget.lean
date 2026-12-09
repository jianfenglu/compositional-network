import CompositionalNetwork.CLT.WeightedCompactTimeMesh

/-! A continuous secant cost vanishing on the time diagonal vanishes
uniformly on a compact pair of genuine response paths. -/
namespace CompositionalNetwork.CLT
open Set

theorem compact_responseSecantBudget_uniform
    {τ U V : Type*} [MetricSpace τ] [CompactSpace τ]
    [NormedAddCommGroup U] [NormedAddCommGroup V]
    (Q : Set (C(τ,U) × C(τ,V))) (hQ : IsCompact Q)
    {D ε : ℝ} (hD : 0 ≤ D) (hε : 0 < ε) :
    ∃ δ > 0, ∀ w ∈ Q, ∀ (t u : τ), dist t u < δ →
      D*(‖w.1 t-w.1 u‖+‖w.2 t-w.2 u‖+dist t u*(‖w.1 u‖+‖w.2 u‖)) ≤ ε := by
  let Ω := (C(τ,U) × C(τ,V)) × (τ × τ)
  let F (q : Ω) := D*(‖q.1.1 q.2.1-q.1.1 q.2.2‖+
    ‖q.1.2 q.2.1-q.1.2 q.2.2‖+dist q.2.1 q.2.2*(‖q.1.1 q.2.2‖+‖q.1.2 q.2.2‖))
  have hUt : Continuous (fun q : Ω => q.1.1 q.2.1) :=
    continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  have hUu : Continuous (fun q : Ω => q.1.1 q.2.2) :=
    continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
  have hVt : Continuous (fun q : Ω => q.1.2 q.2.1) :=
    continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  have hVu : Continuous (fun q : Ω => q.1.2 q.2.2) :=
    continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
  have hd : Continuous (fun q : Ω => dist q.2.1 q.2.2) :=
    (continuous_fst.comp continuous_snd).dist (continuous_snd.comp continuous_snd)
  have hF : Continuous F := continuous_const.mul
    (((hUt.sub hUu).norm.add (hVt.sub hVu).norm).add (hd.mul (hUu.norm.add hVu.norm)))
  have hU : UniformContinuousOn F (Q ×ˢ (Set.univ : Set (τ×τ))) :=
    (hQ.prod isCompact_univ).uniformContinuousOn_of_continuous hF.continuousOn
  obtain ⟨δ,hδ,hD'⟩ := Metric.uniformContinuousOn_iff.mp hU ε hε
  refine ⟨δ,hδ,?_⟩
  intro w hw t u htu
  have hdist : dist ((w,(t,u)):Ω) (w,(u,u)) = dist t u := by
    simp only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,max_eq_right dist_nonneg]
  have ht := hD' (w,(t,u)) ⟨hw,mem_univ _⟩ (w,(u,u)) ⟨hw,mem_univ _⟩ (hdist ▸ htu)
  have hz : F (w,(u,u)) = 0 := by simp [F]
  rw [hz,Real.dist_eq,sub_zero,abs_of_nonneg (by dsimp [F]; positivity)] at ht
  exact ht.le

end CompositionalNetwork.CLT
