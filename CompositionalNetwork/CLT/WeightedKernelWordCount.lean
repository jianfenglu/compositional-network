import CompositionalNetwork.CLT.SamplingGridForcing
import Mathlib.Data.Fintype.EquivFin

/-! The finite index combinatorics of the eight-slot fourth moment in C.10. -/
namespace CompositionalNetwork

/-- If no index occupies exactly one slot, an eight-slot word uses at
most four distinct indices. The statement allows diagonal kernel terms. -/
theorem weightedKernelWord_image_card_le_four
    {ι : Type*} [DecidableEq ι] (f : Fin 8 → ι)
    (h : ∀ i, (Finset.univ.filter (fun j => f j=i)).card ≠ 1) :
    (Finset.univ.image f).card ≤ 4 := by
  let R := Finset.univ.image f
  have hb (i : ι) (hi : i ∈ R) : 2 ≤ (Finset.univ.filter (fun j => f j=i)).card := by
    have hPos : 0 < (Finset.univ.filter (fun j => f j=i)).card := by
      apply Finset.card_pos.mpr
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
      exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
    have hh := h i
    omega
  have hf : (∑ i ∈ R,(Finset.univ.filter (fun j => f j=i)).card) = 8 := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := f)
      (fun i hi => Finset.mem_image_of_mem f hi)]
    simp
  have hx : (∑ _i ∈ R, (2:ℕ)) ≤ ∑ i ∈ R,(Finset.univ.filter (fun j => f j=i)).card :=
    Finset.sum_le_sum hb
  simp only [Finset.sum_const,smul_eq_mul,hf] at hx
  change R.card ≤ 4
  omega

set_option maxHeartbeats 700000 in
/-- Number of surviving ordered quadruples in the fourth moment:
encode the eight slots by four abstract colors and then assign each
color to one of the actual layer indices. -/
theorem weightedKernelWord_card_noSingle_le (L : ℕ+) :
    (Finset.univ.filter (fun f : Fin 8 → Fin L =>
      ∀ i, (Finset.univ.filter (fun j => f j=i)).card ≠ 1)).card ≤ 4^8*L.val^4 := by
  classical
  let F : ((Fin 8 → Fin 4) × (Fin 4 → Fin L)) → (Fin 8 → Fin L) :=
    fun pq k => pq.2 (pq.1 k)
  have hsub : (Finset.univ.filter (fun f : Fin 8 → Fin L =>
      ∀ i, (Finset.univ.filter (fun j => f j=i)).card ≠ 1)) ⊆ Finset.univ.image F := by
    intro f hf
    let R := Finset.univ.image f
    have hR : R.card ≤ 4 := weightedKernelWord_image_card_le_four f (Finset.mem_filter.mp hf).2
    have hc : Fintype.card R ≤ Fintype.card (Fin 4) := by simpa using hR
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    let tag (k : Fin 8) : R := ⟨f k,Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
    letI : Nonempty R := ⟨tag 0⟩
    let c : Fin 8 → Fin 4 := e ∘ tag
    let assign : Fin 4 → Fin L := Subtype.val ∘ Function.invFun e
    have hcomp : assign ∘ c = f := by
      funext k
      have hh : Function.invFun e (e (tag k)) = tag k :=
        Function.leftInverse_invFun e.injective (tag k)
      exact congrArg (fun a : R => a.val) hh
    have hpair : F (c,assign) = f := hcomp
    exact Finset.mem_image.mpr ⟨(c,assign),Finset.mem_univ _,hpair⟩
  exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_eq (by simp)

end CompositionalNetwork
