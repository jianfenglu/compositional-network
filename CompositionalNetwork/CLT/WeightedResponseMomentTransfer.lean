import CompositionalNetwork.CLT.WeightedKernelFourthMoment
import CompositionalNetwork.CLT.WeightedKernelJointContinuity
import CompositionalNetwork.CLT.WeightedResponseFiniteSums

/-! C.10 fixed-time response receiver with the genuine sampled-label reuse. -/
namespace CompositionalNetwork
open MeasureTheory
open scoped InnerProductSpace

variable {A E H : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
variable [SecondCountableTopology A] [Nonempty A]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- Fixed-time fourth moment for a native bounded linear response readout.
Its sampled operator and its forcing reuse the same indexed labels. The
drawing law is exactly the product of the different depth marginals. -/
theorem weightedResponse_fourthMoment_of_centeredColumns
    {n : ℕ} (I : Finset (Fin (n+1)))
    (ν : Fin (n+1) → Measure A) [∀ i, IsProbabilityMeasure (ν i)]
    (R : Fin (n+1) → A → E →L[ℝ] H) {M W : ℝ}
    (hM : 0 ≤ M) (hW : 0 ≤ W)
    (hR : ∀ i v, Continuous (fun a => R i a v))
    (hB : ∀ i a, ‖R i a‖ ≤ M)
    (w : Fin (n+1) → A → E)
    (hC : ∀ j, Continuous (w j)) (hBW : ∀ j b, ‖w j b‖ ≤ W)
    (hI : ∀ j, Integrable (w j) (ν j))
    (h₀ : ∀ j, (∫ b, w j b ∂ν j) = 0) :
    let L : ℕ+ := ⟨n+1,Nat.succ_pos _⟩
    let hRm := fun i v => (hR i v).aestronglyMeasurable (μ := ν i)
    let V (a : Fin (n+1) → A) := (L.val:ℝ)⁻¹ •
      (∑ i ∈ I, (R i (a i)-averagedWeightedReadout (ν i) (R i) M (hRm i) (hB i))
        ((Real.sqrt (L.val:ℝ))⁻¹ • ∑ j, w j (a j)))
    (∫ a, ‖V a‖^4 ∂Measure.pi ν) ≤ (4:ℝ)^8*(2*M*W)^4/((L.val:ℝ)^2) := by
  classical
  intro L hRm V
  let K (i j : Fin (n+1)) (a b : A) : H := if i ∈ I then
    twoCenteredWeightedKernel (ν i) (R i) M (hRm i) (hB i) (w j) a b else 0
  have hKm (i j) : Measurable (Function.uncurry (K i j)) := by
    by_cases hi : i ∈ I
    · simpa only [K,if_pos hi] using (continuous_twoCenteredWeightedKernel_uncurry
        (ν i) (R i) M (hRm i) (hB i) (w j) (hR i) (hC j)).measurable
    · simpa only [K,if_neg hi,Function.uncurry] using
        (measurable_const : Measurable (fun _ : A×A => (0:H)))
  have hKb (i j a b) : ‖K i j a b‖ ≤ 2*M*W := by
    by_cases hi : i ∈ I
    · simp only [K,if_pos hi]
      exact (norm_twoCenteredWeightedKernel_le (ν i) (R i) M (hRm i) (hB i) (w j) a b).trans
        (mul_le_mul_of_nonneg_left (hBW j b) (by positivity))
    · simp only [K,if_neg hi,norm_zero]
      positivity
  have hL (i j b) : (∫ a, K i j a b ∂ν i) = 0 := by
    by_cases hi : i ∈ I
    · simpa only [K,if_pos hi] using
        twoCenteredWeightedKernel_integral_left (ν i) (R i) M (hRm i) (hB i) (w j) b
    · simp [K,hi]
  have hP (i j a) : (∫ b, K i j a b ∂ν j) = 0 := by
    by_cases hi : i ∈ I
    · simpa only [K,if_pos hi] using
        twoCenteredWeightedKernel_integral_right (ν i) (ν j) (R i) M (hRm i) (hB i)
          (w j) a (hI j) (h₀ j)
    · simp [K,hi]
  have hEq (a : Fin (n+1) → A) :
      V a = ((L.val:ℝ)⁻¹*(Real.sqrt (L.val:ℝ))⁻¹) • (∑ i, ∑ j, K i j (a i) (a j)) := by
    have hh := weightedResponse_error_eq_double_sum (E:=E) (H:=H) L I ν R M hRm hB w a
    change V a = _ at hh
    rw [hh]
    congr 1
    conv_rhs =>
      enter [2,i]
      rw [show (∑ j, K i j (a i) (a j)) =
          if i ∈ I then (∑ j, twoCenteredWeightedKernel (ν i) (R i) M (hRm i) (hB i)
            (w j) (a i) (a j)) else 0 by
        by_cases hi : i ∈ I <;> simp [K,hi]]
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
    rfl
  simp_rw [hEq]
  simpa only [L,PNat.mk_coe,Nat.cast_add,Nat.cast_one] using
    weightedKernel_fourthMoment_scaled ν K hKm (by positivity : 0 ≤ 2*M*W) hKb hL hP

end CompositionalNetwork
