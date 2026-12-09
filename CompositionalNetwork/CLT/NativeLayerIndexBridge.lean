import CompositionalNetwork.CLT.NativeTaggedResponseRiemann
import CompositionalNetwork.CLT.DiscreteSamplingCovariance

/-! Exact C.10/C.11 index bridge. Weighted rows are written over Fin L;
native Riemann cells use the integer prefix or strict suffix. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory
open scoped BigOperators

variable {E : Type*} [AddCommMonoid E]

theorem native_sum_fin_prefix_eq_natRange (L k : ℕ) (hk : k ≤ L) (f : ℕ → E) :
    (∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => j.val < k), f j.val) =
      ∑ j ∈ Finset.range k, f j := by
  rw [Finset.sum_filter]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < k then f j else 0), ← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun hj => ⟨hj.trans_le hk,hj⟩⟩

theorem native_sum_fin_prefix_eq_natIco (L k : ℕ) (hk : k ≤ L) (f : ℕ → E) :
    (∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => j.val < k), f j.val) =
      ∑ j ∈ Finset.Ico 0 k, f j := by
  rw [native_sum_fin_prefix_eq_natRange L k hk, Finset.range_eq_Ico]

theorem native_sum_fin_suffix_eq_natIco (L k : ℕ) (f : ℕ → E) :
    (∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => k ≤ j.val), f j.val) =
      ∑ j ∈ Finset.Ico k L, f j := by
  rw [Finset.sum_filter]
  rw [Fin.sum_univ_eq_sum_range (fun j => if k ≤ j then f j else 0), ← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, and_comm]

/-- The true unrounded source grid nodes, both left and outgoing. -/
theorem nativeDepthTagNode_eq_llnDepthGrid (L : ℕ+) (j : Fin (L.val+1)) :
    nativeDepthTagNode L.val j.val = llnDepthGrid L j := rfl

theorem nativeDepthTagNode_layerDepth (L : ℕ+) (j : Fin L) :
    nativeDepthTagNode L.val j.val = (layerDepth L j : ℝ) := rfl

end CompositionalNetwork.CLT
