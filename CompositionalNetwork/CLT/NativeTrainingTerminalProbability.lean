import CompositionalNetwork.CLT.NativeWidthProbability
import Mathlib.MeasureTheory.Measure.MeasureSpace

/-! Width-varying C.12 final probability gate. Use the genuine node-event
statement of (226) without assuming a measurable uncountable supremum. -/
namespace CompositionalNetwork.CLT
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
variable (μ : (n : ℕ) → Measure (Ω n))
variable {I : ℕ → Type*}

/-- (288)–(293) imply the final event estimate once the five true C.10
node-event bounds and the physical nonlinear budget have been supplied.
This applies to the original finite initialization product at each width. -/
theorem nativeTraining_vanishes_of_five_nodeEvents
    (E : ∀ n, Ω n → I n → Fin 5 → ℝ)
    (R : ∀ n, Ω n → ℝ)
    (ERR : ∀ n, Ω n → ℝ)
    (hE : ∀ (j : Fin 5) (ε : ℝ), 0 < ε →
      Tendsto (fun n => μ n {a | ∃ i, ε ≤ E n a i j}) atTop (𝓝 0))
    (hR : nativeWidthVanishes μ R)
    (hCore : ∀ ε > (0:ℝ), ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, ∀ a, R n a < δ → (∀ (j : Fin 5) i, E n a i j < δ) →
        ERR n a < ε) :
    nativeWidthVanishes μ ERR := by
  intro ε hε
  obtain ⟨δ,hδ,hn⟩ := hCore ε hε
  let A (n : ℕ) := {a : Ω n | δ ≤ R n a}
  let B (n : ℕ) (j : Fin 5) := {a : Ω n | ∃ i, δ ≤ E n a i j}
  have hb : ∀ᶠ n in atTop, μ n {a | ε ≤ ERR n a} ≤ μ n (A n)+(∑ j : Fin 5, μ n (B n j)) := by
    filter_upwards [hn] with n hh
    have hevent : {a : Ω n | ε ≤ ERR n a} ⊆ A n ∪ ⋃ j : Fin 5, B n j := by
      intro a ha
      by_contra hbad
      have hr : R n a < δ := lt_of_not_ge (fun h => hbad (Or.inl h))
      have hs (j : Fin 5) (i : I n) : E n a i j < δ := lt_of_not_ge
        (fun h => hbad (Or.inr (mem_iUnion.mpr ⟨j,i,h⟩)))
      exact (not_le_of_gt (hh a hr hs)) ha
    refine (measure_mono hevent).trans ((measure_union_le _ _).trans (add_le_add_right ?_ _))
    exact measure_iUnion_fintype_le _ _
  have htB : Tendsto (fun n => ∑ j : Fin 5, μ n (B n j)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finset_sum Finset.univ fun j (_ : j ∈ Finset.univ) => hE j δ hδ)
  have ht : Tendsto (fun n => μ n (A n)+(∑ j : Fin 5, μ n (B n j))) atTop (𝓝 0) := by
    simpa only [zero_add] using (hR δ hδ).add htB
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => zero_le _) hb

end CompositionalNetwork.CLT

