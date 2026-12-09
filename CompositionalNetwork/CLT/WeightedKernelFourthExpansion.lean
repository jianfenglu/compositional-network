import CompositionalNetwork.CLT.WeightedKernelFourthSlots

/-! Exact algebraic expansion of the norm fourth power into eight slots. -/
namespace CompositionalNetwork
open scoped InnerProductSpace

/-- The indexing of the four ordered pairs is an equivalence, not a
lossy recount of repeated or diagonal assignments. -/
noncomputable def weightedKernelPackedSlotsEquiv (I : Type*) :
    (Fin 8 → I) ≃ (Fin 4 → I × I) where
  toFun := fun f j => (f (weightedKernelLeftSlot j),f (weightedKernelRightSlot j))
  invFun := fun d k =>
    let j : Fin 4 := ⟨k.val/2,by have hk := k.isLt; omega⟩
    if k.val%2=0 then (d j).1 else (d j).2
  left_inv := fun f => by
    funext k
    obtain ⟨j,h | h⟩ := weightedKernelSlot_cases k
    · subst k
      simp [weightedKernelLeftSlot]
    · subst k
      simp [weightedKernelRightSlot]
      congr 1
      apply Fin.ext
      dsimp
      omega
  right_inv := fun d => by
    funext j
    apply Prod.ext
    · simp [weightedKernelLeftSlot]
    · simp [weightedKernelRightSlot]
      have hj' : (⟨(2*j.val+1)/2,by have hj := j.isLt; omega⟩ : Fin 4) = j := by
        apply Fin.ext
        dsimp
        omega
      rw [hj']

/-- A finite function sum can be separated into its head and tail. -/
theorem weightedKernel_sum_fin_succ
    {A E : Type*} [Fintype A] [AddCommMonoid E] {n : ℕ}
    (f : (Fin (n+1) → A) → E) :
    (∑ d, f d) = ∑ a : A, ∑ d : Fin n → A, f (Fin.cons a d) := by
  classical
  let e : (Fin (n+1) → A) ≃ A × (Fin n → A) :=
    { toFun := fun v => (v 0,fun i => v i.succ)
      invFun := fun v => Fin.cons v.1 v.2
      left_inv := by
        intro v
        funext i
        induction i using Fin.cases with
        | zero => simp
        | succ i => simp
      right_inv := by intro v; simp }
  have hh : (∑ d, f d) = ∑ v : A × (Fin n → A), f (e.symm v) :=
    Fintype.sum_equiv e _ _ (fun x => by rw [e.symm_apply_apply])
  rw [hh,Fintype.sum_prod_type]
  rfl

/-- For any fixed labels, the weighted Hilbert fourth moment is literally
a sum over eight-slot words; independence is used only in the next step. -/
theorem weightedKernel_norm_sum_four_eq_sum_slots
    {I H : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : I → I → H) :
    ‖∑ i, ∑ j, v i j‖^4 =
      ∑ f : Fin 8 → I, weightedKernelFourthGram fun k =>
        v (f (weightedKernelLeftSlot k)) (f (weightedKernelRightSlot k)) := by
  classical
  let V (ij : I × I) := v ij.1 ij.2
  have hflat : (∑ ij : I × I, V ij) = ∑ i, ∑ j, v i j := Fintype.sum_prod_type _
  let e := weightedKernelPackedSlotsEquiv I
  have hsum : (∑ f : Fin 8 → I, weightedKernelFourthGram (fun k =>
      v (f (weightedKernelLeftSlot k)) (f (weightedKernelRightSlot k)))) =
      ∑ f : Fin 4 → I × I, weightedKernelFourthGram (fun k => V (f k)) :=
    Fintype.sum_equiv e _ _ (fun f => rfl)
  have hPower : ‖∑ ij : I × I,V ij‖^4 =
      ⟪∑ ij : I × I,V ij,∑ ij : I × I,V ij⟫_ℝ *
      ⟪∑ ij : I × I,V ij,∑ ij : I × I,V ij⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    ring
  rw [← hflat,hsum,hPower]
  simp only [weightedKernel_sum_fin_succ (n:=3),weightedKernel_sum_fin_succ (n:=2),
    weightedKernel_sum_fin_succ (n:=1),weightedKernel_sum_fin_succ (n:=0)]
  simp only [sum_inner,inner_sum,Finset.sum_mul,Finset.mul_sum,weightedKernelFourthGram,
    Fin.cons_zero]
  simp
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
    Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))))
  change ⟪V d,V c⟫_ℝ*⟪V b,V a⟫_ℝ = ⟪V a,V b⟫_ℝ*⟪V c,V d⟫_ℝ
  rw [real_inner_comm (V c) (V d), real_inner_comm (V a) (V b), mul_comm]

end CompositionalNetwork
