import CompositionalNetwork.CLT.FiniteGridComparison
import Mathlib.Topology.Order.Lattice

/-! Grid-wide version of the deterministic comparison in (293).
Only the construction/probability of the common residual is separate. -/

namespace CompositionalNetwork.CLT

open MeasureTheory Set
open scoped BigOperators

private theorem gridIndex_nonempty (L : ℕ) : (Finset.range (L+1)).Nonempty :=
  ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ L)⟩

/-- Exact maximum over all L+1 nodes (including input and terminal). -/
noncomputable def gridMaximum (L : ℕ) (f : ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (Finset.range (L+1)).sup' (gridIndex_nonempty L) (fun k => f k t)

theorem continuous_gridMaximum (L : ℕ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ k ≤ L, Continuous (f k)) : Continuous (gridMaximum L f) :=
  Continuous.finset_sup'_apply (gridIndex_nonempty L)
    (fun k hk => hf k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))

set_option maxHeartbeats 1400000 in
/-- Uniform-in-time grid comparison for an arbitrary finite
nonnegative error budget. The prefix and strict suffix inequalities
are exactly the form delivered by (267) and (274); the RMS integral
inequality is the form of (281), not an additional sampled model. -/
theorem finiteGridComparison_uniform
    {L : ℕ} (hL : 0 < L) {T C ε : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (G H : ℕ → ℝ → ℝ) (Q : ℝ → ℝ)
    (hGc : ∀ k ≤ L, Continuous (G k)) (hHc : ∀ k ≤ L, Continuous (H k)) (hQc : Continuous Q)
    (hG₀ : ∀ t ∈ Icc 0 T, ∀ k ≤ L, 0 ≤ G k t)
    (hH₀ : ∀ t ∈ Icc 0 T, ∀ k ≤ L, 0 ≤ H k t)
    (hQ₀ : ∀ t ∈ Icc 0 T, 0 ≤ Q t)
    (hG : ∀ t ∈ Icc 0 T, ∀ k ≤ L,
      G k t ≤ C * Q t + ε + (C / L) * ∑ j ∈ Finset.range k, G j t)
    (hH : ∀ t ∈ Icc 0 T, ∀ k ≤ L,
      H k t ≤ G L t + (C / L) * (∑ j ∈ Finset.Ico k L, H (j+1) t) +
        (C / L) * (∑ j ∈ Finset.Ico k L, G j t) + C * Q t + ε)
    (hQ : ∀ t ∈ Icc 0 T, Q t ≤ C *
      ∫ r in 0..t, Q r + gridMaximum L G r + gridMaximum L H r + ε) :
    let A := Real.exp C * (C+1)
    let B := Real.exp C * (1+C) * (A+1)
    ∀ t ∈ Icc 0 T, Q t + gridMaximum L G t + gridMaximum L H t
      ≤ ((1+A+B) * Real.exp (C * (1+A+B) * T)) * ε := by
  intro A B
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have Hdepth (t : ℝ) (ht : t ∈ Icc 0 T) :=
    finiteGridTriangle_le (fun k => G k t) (fun k => H k t) hL hC (hQ₀ t ht) hε
      (hG₀ t ht) (hH₀ t ht) (hG t ht) (hH t ht)
  have hGu (t : ℝ) (ht : t ∈ Icc 0 T) : gridMaximum L G t ≤ A * (Q t + ε) :=
    Finset.sup'_le _ _ (fun k hk => (Hdepth t ht).1 k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  have hHu (t : ℝ) (ht : t ∈ Icc 0 T) : gridMaximum L H t ≤ B * (Q t + ε) :=
    Finset.sup'_le _ _ (fun k hk => (Hdepth t ht).2 k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  exact triangularComparison_sup_le hQc (continuous_gridMaximum L G hGc) (continuous_gridMaximum L H hHc)
    hT hC hA hB hε hGu hHu hQ

end CompositionalNetwork.CLT
