import CompositionalNetwork.CLT.WeightedKernelFourthExpansion
import CompositionalNetwork.CLT.NativeFiniteFluctuation

/-! The uniform weighted-sampling fourth-moment estimate of (225),
for genuine doubly centered bounded Hilbert kernels on a product law. -/
namespace CompositionalNetwork
open MeasureTheory
open scoped InnerProductSpace

variable {A H : Type*} [MeasurableSpace A] [Nonempty A]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

set_option maxHeartbeats 600000 in
theorem weightedKernel_fourthMoment_unscaled
    {n : ℕ} (μ : Fin (n+1) → Measure A) [∀ i, IsProbabilityMeasure (μ i)]
    (K : Fin (n+1) → Fin (n+1) → A → A → H)
    (hKm : ∀ i j, Measurable (Function.uncurry (K i j)))
    {M : ℝ} (hM : 0 ≤ M) (hKb : ∀ i j a b, ‖K i j a b‖ ≤ M)
    (hKleft : ∀ i j b, (∫ a, K i j a b ∂μ i) = 0)
    (hKright : ∀ i j a, (∫ b, K i j a b ∂μ j) = 0) :
    (∫ a, ‖∑ i, ∑ j, K i j (a i) (a j)‖^4 ∂Measure.pi μ) ≤
      (4:ℝ)^8*((n:ℝ)+1)^4*M^4 := by
  classical
  let F (f : Fin 8 → Fin (n+1)) (a : Fin (n+1) → A) :=
    weightedKernelFourthGram fun k =>
      let i := f (weightedKernelLeftSlot k)
      let j := f (weightedKernelRightSlot k)
      K i j (a i) (a j)
  let S : Finset (Fin 8 → Fin (n+1)) :=
    Finset.univ.filter fun f => ∀ i, (Finset.univ.filter (fun k => f k=i)).card ≠ 1
  have hFMeas (f : Fin 8 → Fin (n+1)) : Measurable (F f) := by
    let v (k : Fin 4) (a : Fin (n+1) → A) :=
      let l := f (weightedKernelLeftSlot k)
      let r := f (weightedKernelRightSlot k)
      K l r (a l) (a r)
    have hMeas (k : Fin 4) : Measurable (v k) := by
      let l := f (weightedKernelLeftSlot k)
      let r := f (weightedKernelRightSlot k)
      have hp : Measurable (fun a : Fin (n+1) → A => (a l,a r)) :=
        (measurable_pi_apply l).prodMk (measurable_pi_apply r)
      exact (hKm l r).comp hp
    exact measurable_weightedKernelFourthGram (fun a k => v k a) hMeas
  have hfB (f : Fin 8 → Fin (n+1)) (a : Fin (n+1) → A) : |F f a| ≤ M^4 :=
    abs_weightedKernelFourthGram_le _ hM (fun _ => hKb _ _ _ _)
  have hFi (f : Fin 8 → Fin (n+1)) : Integrable (F f) (Measure.pi μ) :=
    Integrable.of_bound (hFMeas f).aestronglyMeasurable (M^4)
      (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact hfB f a)
  have hFd (f : Fin 8 → Fin (n+1)) :
      (∫ a, F f a ∂Measure.pi μ) ≤ M^4 := by
    have hM₀ : Integrable (fun _ : Fin (n+1) → A => M^4) (Measure.pi μ) := integrable_const _
    have hJ := integral_mono (hFi f) hM₀ (fun a => (le_abs_self (F f a)).trans (hfB f a))
    simpa only [integral_const,probReal_univ,one_smul] using hJ
  have hF0 (f : Fin 8 → Fin (n+1)) (hf : f ∉ S) :
      (∫ a, F f a ∂Measure.pi μ) = 0 := by
    have hh : ¬ ∀ i, (Finset.univ.filter (fun k => f k=i)).card ≠ 1 := by simpa [S] using hf
    push_neg at hh
    obtain ⟨i,hi⟩ := hh
    exact weightedKernelFourthGram_expect_eq_zero_of_singleton μ K hKm M hKb hKleft hKright f i hi
  have hExact : (∫ a, ‖∑ i, ∑ j, K i j (a i) (a j)‖^4 ∂Measure.pi μ) =
      ∑ f ∈ S, ∫ a, F f a ∂Measure.pi μ := by
    simp_rw [weightedKernel_norm_sum_four_eq_sum_slots]
    change (∫ a, ∑ f, F f a ∂Measure.pi μ) = _
    rw [integral_finset_sum _ (fun f _ => hFi f)]
    symm
    exact Finset.sum_subset (Finset.subset_univ S) (fun f _ hf => hF0 f hf)
  have hcard : S.card ≤ 4^8*(n+1)^4 :=
    weightedKernelWord_card_noSingle_le ⟨n+1,Nat.succ_pos _⟩
  have hc : (S.card : ℝ) ≤ (4:ℝ)^8*((n:ℝ)+1)^4 := by exact_mod_cast hcard
  rw [hExact]
  calc
    _ ≤ ∑ _f ∈ S, M^4 := Finset.sum_le_sum (fun f _ => hFd f)
    _ = (S.card:ℝ)*M^4 := by simp [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

/-- Preserve the literal CLT scaling from (230), rather than change the
rate by paying separately for the diagonal. -/
theorem weightedKernel_fourthMoment_scaled
    {n : ℕ} (μ : Fin (n+1) → Measure A) [∀ i, IsProbabilityMeasure (μ i)]
    (K : Fin (n+1) → Fin (n+1) → A → A → H)
    (hKm : ∀ i j, Measurable (Function.uncurry (K i j)))
    {M : ℝ} (hM : 0 ≤ M) (hKb : ∀ i j a b, ‖K i j a b‖ ≤ M)
    (hKleft : ∀ i j b, (∫ a, K i j a b ∂μ i) = 0)
    (hKright : ∀ i j a, (∫ b, K i j a b ∂μ j) = 0) :
    let L : ℝ := (n:ℝ)+1
    (∫ a, ‖(L⁻¹*(Real.sqrt L)⁻¹) • (∑ i, ∑ j, K i j (a i) (a j))‖^4 ∂Measure.pi μ) ≤
      (4:ℝ)^8*M^4/L^2 := by
  intro L
  have hL : 0 < L := by dsimp [L]; positivity
  have hScale : 0 ≤ L⁻¹*(Real.sqrt L)⁻¹ := by positivity
  simp_rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hScale,mul_pow]
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left
    (weightedKernel_fourthMoment_unscaled μ K hKm hM hKb hKleft hKright)
      (by positivity : 0 ≤ L⁻¹^4*(Real.sqrt L)⁻¹^4)).trans_eq
  change (L⁻¹^4*(Real.sqrt L)⁻¹^4)*((4:ℝ)^8*L^4*M^4) = _
  have hh : (Real.sqrt L)^4 = L^2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt hL.le]
  rw [inv_pow,inv_pow,hh]
  field_simp

end CompositionalNetwork
