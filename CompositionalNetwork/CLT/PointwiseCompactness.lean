import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Compact containment from finite-rank residual tails, before any CLT. -/
namespace CompositionalNetwork
open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

/-- Closed residual constraints and one deterministic radius yield genuine
compactness in an infinite-dimensional Hilbert/Banach output space when
their approximate images have compact closure. -/
theorem isCompact_residual_constraint
    (R : ℝ) (P : ℕ → E → E) (d : ℕ → ℝ)
    (hP : ∀ n, Continuous (P n))
    (hApprox : ∀ n, TotallyBounded (P n '' {x : E | ‖x‖ ≤ R}))
    (hd : ∀ ε > (0 : ℝ), ∃ n, d n < ε) :
    IsCompact ({x : E | ‖x‖ ≤ R} ∩ ⋂ n, {x | ‖x - P n x‖ ≤ d n}) := by
  let K := {x : E | ‖x‖ ≤ R} ∩ ⋂ n, {x | ‖x - P n x‖ ≤ d n}
  have hClosed : IsClosed K := (isClosed_le continuous_norm continuous_const).inter
    (isClosed_iInter fun n => isClosed_le (continuous_id.sub (hP n)).norm continuous_const)
  refine isCompact_iff_totallyBounded_isComplete.2 ⟨?_, hClosed.isComplete⟩
  apply Metric.totallyBounded_iff.2
  intro ε hε
  obtain ⟨n, hn⟩ := hd (ε / 2) (by positivity)
  obtain ⟨C, hCF, hC⟩ := (Metric.totallyBounded_iff.1 (hApprox n)) (ε / 2) (by positivity)
  refine ⟨C, hCF, fun x hx => ?_⟩
  have hxR : ‖x‖ ≤ R := hx.1
  have hxP : ‖x - P n x‖ ≤ d n := (Set.mem_iInter.1 hx.2 n)
  have hY := hC (mem_image_of_mem (P n) hxR)
  simp only [Set.mem_iUnion, Metric.mem_ball] at hY ⊢
  obtain ⟨y, hyC, hy⟩ := hY
  refine ⟨y, hyC, (dist_triangle x (P n x) y).trans_lt ?_⟩
  rw [dist_eq_norm x]
  linarith

variable [MeasurableSpace E]

/-- A summable family of cutoff-uniform tail estimates for nested
approximations gives one compact set for all laws in a family. This
does not require any weak convergence or Hilbert Lindeberg hypothesis. -/
theorem exists_compact_of_uniform_projection_tails
    {A : Type*} (μ : A → Measure E) (R : ℝ) (P : ℕ → E → E) (d : ℕ → ℝ)
    (hP : ∀ n, Continuous (P n))
    (hApprox : ∀ n, TotallyBounded (P n '' {x : E | ‖x‖ ≤ R}))
    (hd : ∀ ε > (0 : ℝ), ∃ n, d n < ε)
    (a : ENNReal) (b : ℕ → ENNReal)
    (hR : ∀ i, μ i {x | R < ‖x‖} ≤ a)
    (hTail : ∀ i n, μ i {x | d n < ‖x - P n x‖} ≤ b n) :
    ∃ K : Set E, IsCompact K ∧ ∀ i, μ i Kᶜ ≤ a + ∑' n, b n := by
  let K := {x : E | ‖x‖ ≤ R} ∩ ⋂ n, {x | ‖x - P n x‖ ≤ d n}
  refine ⟨K, isCompact_residual_constraint R P d hP hApprox hd, fun i => ?_⟩
  have hIncl : Kᶜ ⊆ {x : E | R < ‖x‖} ∪ ⋃ n, {x | d n < ‖x - P n x‖} := by
    intro x hx
    by_contra hh
    apply hx
    refine ⟨?_, Set.mem_iInter.2 fun n => ?_⟩
    · change ‖x‖ ≤ R
      exact le_of_not_gt (fun hu => hh (Or.inl (show x ∈ {y | R < ‖y‖} from hu)))
    · change ‖x - P n x‖ ≤ d n
      exact le_of_not_gt (fun hu => hh (Or.inr (Set.mem_iUnion.2
        ⟨n, show x ∈ {y | d n < ‖y - P n y‖} from hu⟩)))
  apply (measure_mono hIncl).trans
  apply (measure_union_le _ _).trans
  refine add_le_add (hR i) ((measure_iUnion_le _).trans ?_)
  exact ENNReal.tsum_le_tsum (hTail i)

end CompositionalNetwork
