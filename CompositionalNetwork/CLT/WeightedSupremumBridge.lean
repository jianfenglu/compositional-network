import CompositionalNetwork.CLT.WeightedMeshVanishing

/-! Event and literal supremum formulations of the same uniform
vanishing-in-probability statement. -/
namespace CompositionalNetwork.CLT
open MeasureTheory Filter
open scoped ENNReal Topology

theorem tendsto_weightedSupremum_meas_of_nodeEvents
    {Ω I : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {τ : Type*}
    (P : ∀ n, Measure (Ω n)) (V : ∀ n, Ω n → τ → I n → ℝ)
    (h : ∀ ε > 0, Tendsto (fun n => P n {a | ∃ t i, ε ≤ V n a t i}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P n {a | ENNReal.ofReal ε ≤
      (⨆ (t : τ) (i : I n), ENNReal.ofReal (V n a t i))}) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h (ε/2) (by positivity))
    (fun _ => zero_le _)
  intro n
  apply measure_mono
  intro a ha
  by_contra hn
  have h0 (t : τ) (i : I n) : V n a t i ≤ ε/2 := by
    apply le_of_lt
    exact lt_of_not_ge (fun hh => hn ⟨t,i,hh⟩)
  have hb : (⨆ (t : τ) (i : I n), ENNReal.ofReal (V n a t i)) ≤ ENNReal.ofReal (ε/2) :=
    iSup_le (fun t => iSup_le (fun i => ENNReal.ofReal_le_ofReal (h0 t i)))
  have he : ENNReal.ofReal (ε/2) < ENNReal.ofReal ε :=
    (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)
  exact he.not_ge (ha.trans hb)

end CompositionalNetwork.CLT
