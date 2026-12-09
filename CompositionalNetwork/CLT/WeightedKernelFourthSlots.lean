import CompositionalNetwork.CLT.WeightedKernelSingleSlot
import CompositionalNetwork.CLT.WeightedKernelWordCount

/-! The order-two sampled kernel expansion keeps the actual common labels.
A singleton layer contributes linearly in one Hilbert argument, so its
coefficient vanishes under the literal one-coordinate disintegration. -/
namespace CompositionalNetwork
open MeasureTheory
open scoped InnerProductSpace

/-- Left slot in one of the four ordered kernel pairs. -/
def weightedKernelLeftSlot (i : Fin 4) : Fin 8 :=
  ⟨2*i.val, by have := i.isLt; omega⟩

/-- Right slot in one of the four ordered kernel pairs. -/
def weightedKernelRightSlot (i : Fin 4) : Fin 8 :=
  ⟨2*i.val+1, by have := i.isLt; omega⟩

theorem weightedKernelSlot_cases (j : Fin 8) :
    ∃ i : Fin 4, j = weightedKernelLeftSlot i ∨ j = weightedKernelRightSlot i := by
  have hj := j.isLt
  let i : Fin 4 := ⟨j.val/2,by omega⟩
  refine ⟨i,?_⟩
  rcases Nat.mod_two_eq_zero_or_one j.val with h | h
  · left
    apply Fin.ext
    dsimp [weightedKernelLeftSlot,i]
    omega
  · right
    apply Fin.ext
    dsimp [weightedKernelRightSlot,i]
    omega

/-- A singleton fiber is literally one slot, not a distinct-pair count. -/
theorem weightedKernel_unique_slot
    {I : Type*} [DecidableEq I] (f : Fin 8 → I) (i : I)
    (hf : (Finset.univ.filter (fun j => f j=i)).card = 1) :
    ∃ j : Fin 8, f j=i ∧ ∀ k : Fin 8, f k=i → k=j := by
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hf
  have hs (k : Fin 8) : f k = i ↔ k = j := by
    have h : k ∈ Finset.univ.filter (fun k => f k=i) ↔ k ∈ ({j} : Finset (Fin 8)) := by rw [hj]
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton] using h
  exact ⟨j,(hs j).mpr rfl,fun k hk => (hs k).mp hk⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The exact ordered fourth-moment Gram term. -/
def weightedKernelFourthGram (u : Fin 4 → H) : ℝ :=
  ⟪u 0,u 1⟫_ℝ * ⟪u 2,u 3⟫_ℝ

/-- In any one of the four kernel values the Gram expression is an honest
continuous linear map, while the other three kernel values are held fixed. -/
theorem exists_weightedKernelFourthGram_coordinate_readout (u : Fin 4 → H) (i : Fin 4) :
    ∃ C : H →L[ℝ] ℝ, ∀ v, weightedKernelFourthGram (Function.update u i v) = C v := by
  fin_cases i
  · refine ⟨⟪u 2,u 3⟫_ℝ • innerSL ℝ (u 1),?_⟩
    intro v
    simp [weightedKernelFourthGram,real_inner_comm,mul_comm]
  · refine ⟨⟪u 2,u 3⟫_ℝ • innerSL ℝ (u 0),?_⟩
    intro v
    simp [weightedKernelFourthGram,mul_comm]
  · refine ⟨⟪u 0,u 1⟫_ℝ • innerSL ℝ (u 3),?_⟩
    intro v
    simp [weightedKernelFourthGram,real_inner_comm]
  · refine ⟨⟪u 0,u 1⟫_ℝ • innerSL ℝ (u 2),?_⟩
    intro v
    simp [weightedKernelFourthGram]

/-- One term is bounded without any probabilistic assumption. -/
theorem abs_weightedKernelFourthGram_le (u : Fin 4 → H) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ k, ‖u k‖ ≤ M) : |weightedKernelFourthGram u| ≤ M^4 := by
  rw [weightedKernelFourthGram,abs_mul]
  have h (i j : Fin 4) : |⟪u i,u j⟫_ℝ| ≤ M*M :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hu _) (hu _) (norm_nonneg _) hM)
  exact (mul_le_mul (h 0 1) (h 2 3) (abs_nonneg _) (mul_nonneg hM hM)).trans_eq (by ring)

section Product
variable {A : Type*} [MeasurableSpace A] [Nonempty A]
variable [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [CompleteSpace H] in
/-- Measurability of the finite Gram expression, directly from continuous
Hilbert pairing, without any auxiliary probability space. -/
theorem measurable_weightedKernelFourthGram {Ω : Type*} [MeasurableSpace Ω]
    (u : Ω → Fin 4 → H) (hU : ∀ k, Measurable (fun a => u a k)) :
    Measurable (fun a => weightedKernelFourthGram (u a)) := by
  have hc : Continuous (fun x : H × H => ⟪x.1,x.2⟫_ℝ) :=
    continuous_fst.inner continuous_snd
  have hm (i j : Fin 4) : Measurable (fun a => ⟪u a i,u a j⟫_ℝ) :=
    hc.measurable.comp ((hU i).prodMk (hU j))
  exact (hm 0 1).mul (hm 2 3)

/-- A finite-word Gram term with exactly one occurrence of a label
has expectation zero. For all other slots the same physical labels are
kept, including diagonal kernels and arbitrary pair overlap. -/
theorem weightedKernelFourthGram_expect_eq_zero_of_singleton
    {n : ℕ} (μ : Fin (n+1) → Measure A) [∀ i, IsProbabilityMeasure (μ i)]
    (K : Fin (n+1) → Fin (n+1) → A → A → H)
    (hKm : ∀ i j, Measurable (Function.uncurry (K i j)))
    (M : ℝ) (hKb : ∀ i j a b, ‖K i j a b‖ ≤ M)
    (hKleft : ∀ i j b, (∫ a, K i j a b ∂μ i) = 0)
    (hKright : ∀ i j a, (∫ b, K i j a b ∂μ j) = 0)
    (f : Fin 8 → Fin (n+1)) (i : Fin (n+1))
    (hi : (Finset.univ.filter (fun k => f k=i)).card = 1) :
    let h (a : Fin (n+1) → A) (k : Fin 4) :=
      let l := f (weightedKernelLeftSlot k)
      let r := f (weightedKernelRightSlot k)
      K l r (a l) (a r)
    (∫ a, weightedKernelFourthGram (h a) ∂Measure.pi μ) = 0 := by
  classical
  intro h
  have hM : 0 ≤ M := (norm_nonneg (K 0 0 Classical.ofNonempty Classical.ofNonempty)).trans
    (hKb _ _ _ _)
  have hm (k : Fin 4) : Measurable (fun a => h a k) := by
    let l := f (weightedKernelLeftSlot k)
    let r := f (weightedKernelRightSlot k)
    have hp : Measurable (fun a : Fin (n+1) → A => (a l,a r)) :=
      (measurable_pi_apply l).prodMk (measurable_pi_apply r)
    simpa only [h,l,r,Function.comp_apply,Function.uncurry] using (hKm l r).comp hp
  have hf : Integrable (fun a => weightedKernelFourthGram (h a)) (Measure.pi μ) := by
    apply Integrable.of_bound
      (measurable_weightedKernelFourthGram h hm).aestronglyMeasurable (M^4)
    exact ae_of_all _ fun a => by
      rw [Real.norm_eq_abs]
      exact abs_weightedKernelFourthGram_le _ hM (fun k => hKb _ _ _ _)
  apply weightedKernel_integral_eq_zero_of_single_slot μ i _ hf
  intro a
  obtain ⟨j,hj,hunique⟩ := weightedKernel_unique_slot f i hi
  obtain ⟨c,hc | hc⟩ := weightedKernelSlot_cases j
  · have hleft : f (weightedKernelLeftSlot c) = i := hc ▸ hj
    have hright : f (weightedKernelRightSlot c) ≠ i := by
      intro hr
      have hh := congrArg Fin.val ((hunique _ hr).trans hc)
      simp only [weightedKernelLeftSlot,weightedKernelRightSlot] at hh
      omega
    let v : A := Classical.ofNonempty
    let u := h (i.insertNth (α := fun _ => A) v a)
    obtain ⟨C,hC⟩ := exists_weightedKernelFourthGram_coordinate_readout u c
    have hrest (x : A) {k : Fin (n+1)} (hk : k ≠ i) :
        (i.insertNth (α := fun _ => A) x a) k = (i.insertNth (α := fun _ => A) v a) k := by
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hk
      simp
    let r := f (weightedKernelRightSlot c)
    let g (x : A) := K i r x ((i.insertNth (α := fun _ => A) v a) r)
    have he (x : A) : h (i.insertNth (α := fun _ => A) x a) = Function.update u c (g x) := by
      funext k
      by_cases hk : k=c
      · subst k
        simp only [Function.update_self,h,g,r,hleft,Fin.insertNth_apply_same]
        rw [hrest x hright]
      · rw [Function.update_of_ne hk]
        have hl : f (weightedKernelLeftSlot k) ≠ i := by
          intro hl
          have hh := congrArg Fin.val ((hunique _ hl).trans hc)
          simp only [weightedKernelLeftSlot] at hh
          apply hk
          apply Fin.ext
          omega
        have hr : f (weightedKernelRightSlot k) ≠ i := by
          intro hr
          have hh := congrArg Fin.val ((hunique _ hr).trans hc)
          simp only [weightedKernelRightSlot,weightedKernelLeftSlot] at hh
          omega
        simp only [h,u,hrest x hl,hrest x hr]
    have hgm : Measurable g := by
      have hp : Measurable (fun x : A => (x,(i.insertNth (α := fun _ => A) v a) r)) :=
        measurable_id.prodMk measurable_const
      exact (hKm i r).comp hp
    have hg : Integrable g (μ i) :=
      Integrable.of_bound hgm.aestronglyMeasurable M (ae_of_all _ fun x => hKb _ _ _ _)
    simp_rw [he,hC]
    rw [ContinuousLinearMap.integral_comp_comm _ hg,show (∫ x, g x ∂μ i) = 0 from hKleft _ _ _,map_zero]
  · have hright : f (weightedKernelRightSlot c) = i := hc ▸ hj
    have hleft : f (weightedKernelLeftSlot c) ≠ i := by
      intro hl
      have hh := congrArg Fin.val ((hunique _ hl).trans hc)
      simp only [weightedKernelLeftSlot,weightedKernelRightSlot] at hh
      omega
    let v : A := Classical.ofNonempty
    let u := h (i.insertNth (α := fun _ => A) v a)
    obtain ⟨C,hC⟩ := exists_weightedKernelFourthGram_coordinate_readout u c
    have hrest (x : A) {k : Fin (n+1)} (hk : k ≠ i) :
        (i.insertNth (α := fun _ => A) x a) k = (i.insertNth (α := fun _ => A) v a) k := by
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hk
      simp
    let l := f (weightedKernelLeftSlot c)
    let g (x : A) := K l i ((i.insertNth (α := fun _ => A) v a) l) x
    have he (x : A) : h (i.insertNth (α := fun _ => A) x a) = Function.update u c (g x) := by
      funext k
      by_cases hk : k=c
      · subst k
        simp only [Function.update_self,h,g,l,hright,Fin.insertNth_apply_same]
        rw [hrest x hleft]
      · rw [Function.update_of_ne hk]
        have hl : f (weightedKernelLeftSlot k) ≠ i := by
          intro hl
          have hh := congrArg Fin.val ((hunique _ hl).trans hc)
          simp only [weightedKernelLeftSlot,weightedKernelRightSlot] at hh
          omega
        have hr : f (weightedKernelRightSlot k) ≠ i := by
          intro hr
          have hh := congrArg Fin.val ((hunique _ hr).trans hc)
          simp only [weightedKernelRightSlot] at hh
          apply hk
          apply Fin.ext
          omega
        simp only [h,u,hrest x hl,hrest x hr]
    have hgm : Measurable g := by
      have hp : Measurable (fun x : A => ((i.insertNth (α := fun _ => A) v a) l,x)) :=
        measurable_const.prodMk measurable_id
      exact (hKm l i).comp hp
    have hg : Integrable g (μ i) :=
      Integrable.of_bound hgm.aestronglyMeasurable M (ae_of_all _ fun x => hKb _ _ _ _)
    simp_rw [he,hC]
    rw [ContinuousLinearMap.integral_comp_comm _ hg,show (∫ x, g x ∂μ i) = 0 from hKright _ _ _,map_zero]

end Product
end CompositionalNetwork
