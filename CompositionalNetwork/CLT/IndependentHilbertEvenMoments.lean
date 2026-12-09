import CompositionalNetwork.CLT.HilbertEvenMomentStep
import CompositionalNetwork.CLT.IndependentFreshSum

/-! Uniform even moments of Hilbert sums with deterministic row envelopes. -/
namespace CompositionalNetwork
open MeasureTheory ProbabilityTheory Finset Filter
open scoped InnerProductSpace ProbabilityTheory

variable {Ω H ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- A deterministic moment constant, independent of every ambient
probability space, dimension and index set. -/
noncomputable def hilbertEvenMomentConstant : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k+2 => 1 + ((4*((k:ℝ)+2)*((k:ℝ)+1)+2*((k:ℝ)+2))*(4:ℝ)^(k+1))*
      (hilbertEvenMomentConstant (k+1)+1)

/-- Exact martingale-moment supplier needed for the forcing increments.
The constant is fixed by the moment order alone. No dimension or row
size occurs, and the summands need not have a common law. -/
theorem hilbert_evenMoment_independent_sum (m : ℕ) :
    1 ≤ hilbertEvenMomentConstant m ∧
      ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → H)
        (_ : ∀ i, Measurable (X i)) (_ : iIndepFun X μ)
        (b : ι → ℝ) (_ : ∀ i, 0 ≤ b i)
        (_ : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b i)
        (_ : ∀ i, (∫ ω, X i ω ∂μ) = 0) (S : Finset ι),
        (∫ ω, (‖∑ i ∈ S, X i ω‖^2)^m ∂μ) ≤ hilbertEvenMomentConstant m * (∑ i ∈ S, (b i)^2)^m := by
  classical
  induction m using Nat.strong_induction_on with
  | h m hm =>
    cases m with
    | zero =>
      exact ⟨le_rfl, fun μ _ X _ _ b _ _ _ S => by simp [hilbertEvenMomentConstant]⟩
    | succ m =>
      cases m with
      | zero =>
        refine ⟨le_rfl,?_⟩
        intro μ _ X hX hi b hb hBound h0 S
        let j (i : S) : ι := i
        let B := ∑ i ∈ S, b i
        have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => hb i
        have ho (i : S) : ∀ᵐ ω ∂μ, ‖X (j i) ω‖ ≤ B :=
          (hBound _).mono fun _ h => h.trans (Finset.single_le_sum (fun i _ => hb i) i.property)
        have H := integral_norm_sum_sq_eq_sum_integral_norm_sq (fun i : S => X (j i))
          (fun i => hX (j i)) (hi.precomp (show Function.Injective j from Subtype.val_injective))
          hB ho (fun i => h0 (j i))
        have hEq (ω : Ω) : (∑ i : S, X (j i) ω) = ∑ i ∈ S, X i ω :=
          Finset.sum_attach S (fun i => X i ω)
        simp_rw [hEq] at H
        simp only [Nat.zero_add, hilbertEvenMomentConstant, pow_one, one_mul]
        rw [H, show (∑ i : S, ∫ ω, ‖X (j i) ω‖^2 ∂μ) = ∑ i ∈ S, ∫ ω, ‖X i ω‖^2 ∂μ from
          Finset.sum_attach S (fun i => ∫ ω, ‖X i ω‖^2 ∂μ)]
        apply Finset.sum_le_sum
        intro i _
        have hB' : ∀ᵐ ω ∂μ, ‖X i ω‖^2 ≤ (b i)^2 := (hBound i).mono fun _ h =>
          pow_le_pow_left₀ (norm_nonneg _) h 2
        have hInt : Integrable (fun ω => ‖X i ω‖^2) μ :=
          Integrable.of_bound ((hX i).norm.pow_const 2).aestronglyMeasurable _
            (hB'.mono fun ω h => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖X i ω‖)]
              exact h)
        simpa only [integral_const,probReal_univ,one_smul] using
          integral_mono_ae hInt (integrable_const ((b i)^2)) hB'
      | succ k =>
        let D := hilbertEvenMomentConstant (k+1)
        obtain ⟨hD,hLower⟩ := hm (k+1) (Nat.lt_succ_self (k+1))
        let J : ℝ := (4*((k:ℝ)+2)*((k:ℝ)+1)+2*((k:ℝ)+2))*(4:ℝ)^(k+1)
        have hJ : 0 ≤ J := by dsimp [J]; positivity
        let C : ℝ := 1+J*(D+1)
        have hD₀ : 0 ≤ D := zero_le_one.trans hD
        have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
        change 1 ≤ C ∧ _
        refine ⟨hC,?_⟩
        intro μ _ X hX hi b hb hBound h0 S
        induction S using Finset.induction_on with
        | empty => simp
        | insert i S hiS ih =>
          let Y (ω : Ω) := ∑ j ∈ S, X j ω
          let u := ∑ j ∈ S, (b j)^2
          let v := (b i)^2
          have hu : 0 ≤ u := Finset.sum_nonneg fun j _ => sq_nonneg _
          have hv : 0 ≤ v := sq_nonneg _
          have hY : Measurable Y := Finset.measurable_sum S fun j _ => hX j
          have hYi : IndepFun Y (X i) μ := indepFun_finset_sum_fresh X hX hi S hiS
          have hYB : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ ∑ j ∈ S, b j := by
            have H : ∀ᵐ ω ∂μ, ∀ j : ι, ‖X j ω‖ ≤ b j := ae_all_iff.2 hBound
            filter_upwards [H] with ω hω
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hω j)
          have hStep := integral_hilbert_evenPower_add_le hY (hX i) hYi hYB (hBound i) (h0 i) k
          dsimp only at hStep
          have hLo : (∫ ω, (‖Y ω‖^2)^(k+1) ∂μ) ≤ D*u^(k+1) :=
            hLower μ X hX hi b hb hBound h0 S
          have hEq (ω : Ω) : (∑ j ∈ insert i S, X j ω) = Y ω + X i ω := by
            rw [Finset.sum_insert hiS,add_comm]
          simp_rw [hEq]
          rw [Finset.sum_insert hiS,add_comm ((b i)^2)]
          change (∫ ω, (‖Y ω + X i ω‖^2)^(k+2) ∂μ) ≤ C*(u+v)^(k+2)
          apply hStep.trans
          have hD' : J*D ≤ C := by dsimp [C]; nlinarith only [hJ]
          have hJ' : J ≤ C := by dsimp [C]; nlinarith only [mul_nonneg hJ hD₀]
          have hA : u^(k+1)+v^(k+1) ≤ (u+v)^(k+1) := pow_add_pow_le hu hv (by omega)
          have hA' : u^(k+2)+v*u^(k+1)+v^(k+2) ≤ (u+v)^(k+2) := by
            rw [pow_succ (u+v) (k+1), pow_succ u (k+1), pow_succ v (k+1)]
            have H := mul_le_mul_of_nonneg_right hA (add_nonneg hu hv)
            nlinarith only [H,mul_nonneg (pow_nonneg hv (k+1)) hu]
          calc
            _ ≤ C*u^(k+2)+J*v*(D*u^(k+1)+v^(k+1)) :=
              add_le_add ih (mul_le_mul_of_nonneg_left (add_le_add hLo le_rfl) (mul_nonneg hJ hv))
            _ = C*u^(k+2)+(J*D)*(v*u^(k+1))+J*(v^(k+2)) := by
              rw [pow_succ v (k+1)]
              ring
            _ ≤ C*u^(k+2)+C*(v*u^(k+1))+C*(v^(k+2)) :=
              add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hD' (by positivity)))
                (mul_le_mul_of_nonneg_right hJ' (pow_nonneg hv _))
            _ = C*(u^(k+2)+v*u^(k+1)+v^(k+2)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hA' (zero_le_one.trans hC)

end CompositionalNetwork
