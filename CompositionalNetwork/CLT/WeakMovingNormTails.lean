import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Weak convergence alone controls moving norm tails for the vanishing
training-loss quadratic term. No path-space second or fourth moment
is inferred from weak convergence. -/
namespace CompositionalNetwork.CLT
open MeasureTheory Filter Set
open scoped Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- Norm thresholds tending to infinity have vanishing probability under
any weakly converging probability laws. The fixed comparison sets are
closed; the actual limit probability determines how far out to cut. -/
theorem norm_tail_tendsto_zero_of_weak
    (P : ℕ → ProbabilityMeasure E) (Q : ProbabilityMeasure E) (hP : Tendsto P atTop (𝓝 Q))
    (r : ℕ → ℝ) (hr : Tendsto r atTop atTop) :
    Tendsto (fun n => (P n : Measure E) {x | r n ≤ ‖x‖}) atTop (𝓝 0) := by
  let S (k : ℕ) : Set E := {x | (k:ℝ) ≤ ‖x‖}
  have hS (k : ℕ) : IsClosed (S k) := isClosed_le continuous_const continuous_norm
  have hAnti : Antitone S := by
    intro i j hij x hx
    change (i:ℝ) ≤ ‖x‖
    exact (Nat.cast_le.2 hij).trans hx
  have hEmpty : (⋂ k, S k) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro x hx
    obtain ⟨j,hj⟩ := exists_nat_gt ‖x‖
    exact (not_le_of_gt hj) ((Set.mem_iInter.1 hx) j)
  have hQ0 : Tendsto (fun k => (Q : Measure E) (S k)) atTop (𝓝 0) := by
    simpa only [hEmpty,measure_empty,Function.comp_def] using
      (tendsto_measure_iInter_atTop (μ:=(Q : Measure E))
        (fun k => (hS k).measurableSet.nullMeasurableSet) hAnti
        ⟨0,measure_ne_top _ _⟩)
  apply tendsto_order.2
  constructor
  · intro z hz
    exact (not_lt_of_ge (zero_le z) hz).elim
  · intro z hz
    obtain ⟨k,hk⟩ := (hQ0.eventually_lt_const hz).exists
    have hsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hP (hS k)
    have hev := eventually_lt_of_limsup_lt (hsup.trans_lt hk)
    filter_upwards [hev,hr.eventually_ge_atTop (k:ℝ)] with n hn hrn
    exact (measure_mono fun x hx => hrn.trans hx).trans_lt hn

end CompositionalNetwork.CLT
