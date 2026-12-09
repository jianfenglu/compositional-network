import CompositionalNetwork.CLT.NativeTrainingTerminalProbability

/-! The final probability transfer uses a measurable Taylor budget and the
five native sampling node events, without requiring measurability of an
uncountable supremum. The deterministic bound may hold almost everywhere. -/
namespace CompositionalNetwork.CLT
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators

variable {Ω I J : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

theorem nativeTraining_nodeLimit_of_sixEvents
    (μ : (n : ℕ) → Measure (Ω n))
    (B : (n : ℕ) → Ω n → ℝ)
    (E : (n : ℕ) → Ω n → I n → Fin 5 → ℝ)
    (U : (n : ℕ) → Ω n → J n → ℝ)
    (hB : nativeWidthVanishes μ B)
    (hE : ∀ (j : Fin 5) (τ : ℝ), 0 < τ →
      Tendsto (fun n => μ n {a | ∃ i, τ ≤ E n a i j}) atTop (𝓝 0))
    (hCore : ∀ e > (0:ℝ), ∃ τ > (0:ℝ), ∀ n,
      ∀ᵐ a ∂μ n, B n a < τ → (∀ i j, E n a i j < τ) → ∀ k, U n a k < e) :
    ∀ e > (0:ℝ), Tendsto (fun n => μ n {a | ∃ k, e ≤ U n a k}) atTop (𝓝 0) := by
  intro e he
  obtain ⟨τ,hτ,hRows⟩ := hCore e he
  let A (n : ℕ) := {a : Ω n | τ ≤ B n a}
  let C (n : ℕ) (j : Fin 5) := {a : Ω n | ∃ i, τ ≤ E n a i j}
  have hb (n : ℕ) : μ n {a | ∃ k, e ≤ U n a k} ≤ μ n (A n)+(∑ j : Fin 5, μ n (C n j)) := by
    have hevent : ∀ᵐ a ∂μ n, a ∈ {a | ∃ k, e ≤ U n a k} → a ∈ A n ∪ ⋃ j, C n j := by
      filter_upwards [hRows n] with a hh
      rintro ⟨k,hk⟩
      by_contra hn
      have hA : B n a < τ := lt_of_not_ge (fun h => hn (Or.inl h))
      have hC (i : I n) (j : Fin 5) : E n a i j < τ :=
        lt_of_not_ge (fun h => hn (Or.inr (mem_iUnion.mpr ⟨j,i,h⟩)))
      exact (not_le_of_gt (hh hA hC k)) hk
    refine (measure_mono_ae hevent).trans ((measure_union_le _ _).trans ?_)
    exact add_le_add le_rfl (measure_iUnion_fintype_le _ _)
  have hC : Tendsto (fun n => ∑ j : Fin 5, μ n (C n j)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finset_sum Finset.univ fun j (_ : j ∈ Finset.univ) => hE j τ hτ)
  have ht : Tendsto (fun n => μ n (A n)+(∑ j : Fin 5, μ n (C n j))) atTop (𝓝 0) := by
    simpa only [zero_add] using (hB τ hτ).add hC
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le _) hb

end CompositionalNetwork.CLT
