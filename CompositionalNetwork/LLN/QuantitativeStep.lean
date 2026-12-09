module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quantitative Hilbert-space steps for the auxiliary LLN

Ye Feng, *Law of Large Numbers and Central Limit Theorem for Trained
Compositional Networks*, Appendix B.1, (118)–(130), pp. 31–33. The
one-step lemma works with the **unscaled** error. The same kernel
can be used for the intermediate adjoint in Appendix B.3 after reversing
the index. Neither the continuum characteristics nor the trained LLN
are assumed to have been constructed in this file.
-/

namespace CompositionalNetwork

open MeasureTheory
open scoped InnerProductSpace ProbabilityTheory

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Hilbert-space version of (119), retaining only the cross term
that will be centered by independence. -/
theorem auxError_norm_sq_le (e i j k : E) {h C B : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hB : 0 ≤ B)
    (hi : ‖i‖ ≤ C * h * ‖e‖) (hk : ‖k‖ ≤ B * h ^ 2) :
    ‖e + i + j + k‖ ^ 2 ≤
      (1 + (2 * C + 3 * C ^ 2 + 1) * h) * ‖e‖ ^ 2 +
        2 * ⟪e, j⟫_ℝ + 3 * ‖j‖ ^ 2 + 4 * B ^ 2 * h ^ 2 := by
  have hsq (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) : u ^ 2 ≤ v ^ 2 :=
    pow_le_pow_left₀ hu huv 2
  have hnorm : ‖i + j + k‖ ≤ ‖i‖ + ‖j‖ + ‖k‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
  have hsum : ‖i + j + k‖ ^ 2 ≤ 3 * (‖i‖ ^ 2 + ‖j‖ ^ 2 + ‖k‖ ^ 2) := by
    calc
      ‖i + j + k‖ ^ 2 ≤ (‖i‖ + ‖j‖ + ‖k‖) ^ 2 :=
        hsq _ _ (norm_nonneg _) hnorm
      _ ≤ _ := by
        nlinarith [sq_nonneg (‖i‖ - ‖j‖), sq_nonneg (‖i‖ - ‖k‖),
          sq_nonneg (‖j‖ - ‖k‖)]
  have hh2 : h ^ 2 ≤ h := by nlinarith [mul_nonneg (le_of_lt hh) (sub_nonneg.mpr hh1)]
  have h_i_sq : ‖i‖ ^ 2 ≤ C ^ 2 * h * ‖e‖ ^ 2 := by
    calc
      ‖i‖ ^ 2 ≤ (C * h * ‖e‖) ^ 2 := hsq _ _ (norm_nonneg _) hi
      _ = (C ^ 2 * ‖e‖ ^ 2) * h ^ 2 := by ring
      _ ≤ (C ^ 2 * ‖e‖ ^ 2) * h := mul_le_mul_of_nonneg_left hh2 (by positivity)
      _ = _ := by ring
  have h_k_sq : ‖k‖ ^ 2 ≤ B ^ 2 * h ^ 2 := by
    calc
      ‖k‖ ^ 2 ≤ (B * h ^ 2) ^ 2 := hsq _ _ (norm_nonneg _) hk
      _ ≤ (B * h) ^ 2 := hsq _ _ (by positivity) (mul_le_mul_of_nonneg_left hh2 hB)
      _ = _ := by ring
  have h_i_dot : ⟪e, i⟫_ℝ ≤ C * h * ‖e‖ ^ 2 := by
    calc
      ⟪e, i⟫_ℝ ≤ ‖e‖ * ‖i‖ := real_inner_le_norm _ _
      _ ≤ ‖e‖ * (C * h * ‖e‖) := mul_le_mul_of_nonneg_left hi (norm_nonneg _)
      _ = _ := by ring
  have h_k_dot : 2 * ⟪e, k⟫_ℝ ≤ h * ‖e‖ ^ 2 + B ^ 2 * h ^ 2 := by
    calc
      2 * ⟪e, k⟫_ℝ ≤ 2 * ‖e‖ * (B * h ^ 2) := by
        have H := (real_inner_le_norm e k).trans (mul_le_mul_of_nonneg_left hk (norm_nonneg e))
        linarith
      _ ≤ h * ‖e‖ ^ 2 + B ^ 2 * h ^ 2 := by
        have H := mul_nonneg (le_of_lt hh) (sq_nonneg (‖e‖ - B * h))
        have H' := mul_le_mul_of_nonneg_left hh1 (show 0 ≤ B ^ 2 * h ^ 2 by positivity)
        nlinarith
  rw [show e + i + j + k = e + (i + j + k) by abel, norm_add_sq_real,
    inner_add_right, inner_add_right]
  linarith

end Geometry

section Centering

variable {Ω E : Type*} [MeasurableSpace Ω]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {μ : Measure Ω}

/-- The centered independent Euclidean cross term from (129). The
caller obtains independence from measurability of the old error with
respect to the strict layer prefix. The scalar integral API also
supplies integrability of the cross term. -/
theorem integral_inner_eq_zero_of_indepFun_of_integral_zero
    {d : Type*} [Fintype d] [MeasurableSpace (EuclideanSpace ℝ d)]
    [BorelSpace (EuclideanSpace ℝ d)] {e j : Ω → EuclideanSpace ℝ d}
    (hind : e ⟂ᵢ[μ] j) (he : Integrable e μ)
    (hj : Integrable j μ) (hcenter : (∫ ω, j ω ∂μ) = 0) :
    Integrable (fun ω => ⟪e ω, j ω⟫_ℝ) μ ∧
      (∫ ω, ⟪e ω, j ω⟫_ℝ ∂μ) = 0 := by
  classical
  let P (n : d) := EuclideanSpace.proj (𝕜 := ℝ) n
  have hprod (n : d) : (fun ω => P n (e ω)) ⟂ᵢ[μ] (fun ω => P n (j ω)) :=
    hind.comp (P n).continuous.measurable (P n).continuous.measurable
  have heP (n : d) : Integrable (fun ω => P n (e ω)) μ := (P n).integrable_comp he
  have hjP (n : d) : Integrable (fun ω => P n (j ω)) μ := (P n).integrable_comp hj
  have hIC (n : d) : Integrable (fun ω => P n (e ω) * P n (j ω)) μ :=
    (hprod n).integrable_mul (heP n) (hjP n)
  have hm (n : d) : (∫ ω, P n (e ω) * P n (j ω) ∂μ) = 0 := by
    rw [(hprod n).integral_fun_mul_eq_mul_integral (heP n).aestronglyMeasurable
      (hjP n).aestronglyMeasurable, (P n).integral_comp_comm hj, hcenter, map_zero, mul_zero]
  have hid : (fun ω => ⟪e ω, j ω⟫_ℝ) =
      fun ω => ∑ n, P n (e ω) * P n (j ω) := by
    funext ω
    simp [PiLp.inner_apply, P, mul_comm]
  rw [hid]
  have hfin (s : Finset d) :
      Integrable (fun ω => ∑ n ∈ s, P n (e ω) * P n (j ω)) μ ∧
      (∫ ω, ∑ n ∈ s, P n (e ω) * P n (j ω) ∂μ) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert n s hn ih =>
      have hsplit := integral_add (hIC n) ih.1
      refine ⟨?_, ?_⟩
      · apply ((hIC n).add ih.1).congr
        filter_upwards [] with ω
        simp [Finset.sum_insert hn]
      · rw [hm n, ih.2, add_zero] at hsplit
        simpa only [Finset.sum_insert hn, Pi.add_apply] using hsplit
  exact hfin Finset.univ

/-- The centered scaled sampling increment (124), with its expectation
taken under the initialization measure. -/
theorem integral_scaled_sub_integral_eq_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [IsProbabilityMeasure μ] {X : Ω → F} (hX : Integrable X μ) (h : ℝ) :
    Integrable (fun ω => h • (X ω - ∫ w, X w ∂μ)) μ ∧
      (∫ ω, h • (X ω - ∫ w, X w ∂μ) ∂μ) = 0 := by
  let m := ∫ w, X w ∂μ
  have hs : Integrable (fun ω => X ω - m) μ := hX.sub (integrable_const m)
  refine ⟨hs.smul h, ?_⟩
  have H : (∫ ω, X ω - m ∂μ) = 0 := by
    rw [integral_sub hX (integrable_const m), integral_const]
    simp [m]
  rw [integral_smul, H, smul_zero]

/-- Integrating the pointwise Hilbert bound with the one surviving cross
term centered gives the quantitative unscaled recursion. The probability
measure is the initialization law, not the manuscript's data law. -/
theorem integral_auxError_norm_sq_le [IsProbabilityMeasure μ]
    {e i j k : Ω → E} {h C B V : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hB : 0 ≤ B)
    (hi : ∀ᵐ ω ∂μ, ‖i ω‖ ≤ C * h * ‖e ω‖)
    (hk : ∀ᵐ ω ∂μ, ‖k ω‖ ≤ B * h ^ 2)
    (he : Integrable (fun ω => ‖e ω‖ ^ 2) μ)
    (hj : Integrable (fun ω => ‖j ω‖ ^ 2) μ)
    (hint : Integrable (fun ω => ⟪e ω, j ω⟫_ℝ) μ)
    (hsum : Integrable (fun ω => ‖e ω + i ω + j ω + k ω‖ ^ 2) μ)
    (hcross : (∫ ω, ⟪e ω, j ω⟫_ℝ ∂μ) = 0)
    (hnoise : (∫ ω, ‖j ω‖ ^ 2 ∂μ) ≤ V * h ^ 2) :
    (∫ ω, ‖e ω + i ω + j ω + k ω‖ ^ 2 ∂μ) ≤
      (1 + (2 * C + 3 * C ^ 2 + 1) * h) * (∫ ω, ‖e ω‖ ^ 2 ∂μ) +
        (3 * V + 4 * B ^ 2) * h ^ 2 := by
  let A := 1 + (2 * C + 3 * C ^ 2 + 1) * h
  let D := 4 * B ^ 2 * h ^ 2
  let f₁ : Ω → ℝ := fun ω => A * ‖e ω‖ ^ 2
  let f₂ : Ω → ℝ := fun ω => 2 * ⟪e ω, j ω⟫_ℝ
  let f₃ : Ω → ℝ := fun ω => 3 * ‖j ω‖ ^ 2
  let f₄ : Ω → ℝ := fun _ => D
  let g : Ω → ℝ := f₁ + f₂ + f₃ + f₄
  have h₁ : Integrable f₁ μ := he.const_mul A
  have h₂ : Integrable f₂ μ := hint.const_mul 2
  have h₃ : Integrable f₃ μ := hj.const_mul 3
  have h₄ : Integrable f₄ μ := integrable_const D
  have hg : Integrable g μ := (((h₁.add h₂).add h₃).add h₄)
  have hle : (∫ ω, ‖e ω + i ω + j ω + k ω‖ ^ 2 ∂μ) ≤ ∫ ω, g ω ∂μ := by
    apply integral_mono_ae hsum hg
    filter_upwards [hi, hk] with ω hiω hkω
    exact auxError_norm_sq_le _ _ _ _ hh hh1 hB hiω hkω
  have h_g : (∫ ω, g ω ∂μ) =
      A * (∫ ω, ‖e ω‖ ^ 2 ∂μ) + 3 * (∫ ω, ‖j ω‖ ^ 2 ∂μ) + D := by
    change integral μ (f₁ + f₂ + f₃ + f₄) = _
    have h12 : integral μ (f₁ + f₂) = integral μ f₁ + integral μ f₂ :=
      integral_add h₁ h₂
    have h123 : integral μ (f₁ + f₂ + f₃) = integral μ (f₁ + f₂) + integral μ f₃ :=
      integral_add (h₁.add h₂) h₃
    have h1234 : integral μ (f₁ + f₂ + f₃ + f₄) =
        integral μ (f₁ + f₂ + f₃) + integral μ f₄ :=
      integral_add ((h₁.add h₂).add h₃) h₄
    rw [h1234, h123, h12]
    dsimp [f₁, f₂, f₃, f₄]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, hcross, integral_const]
    simp
  calc
    _ ≤ ∫ ω, g ω ∂μ := hle
    _ = A * (∫ ω, ‖e ω‖ ^ 2 ∂μ) + 3 * (∫ ω, ‖j ω‖ ^ 2 ∂μ) + D := h_g
    _ ≤ A * (∫ ω, ‖e ω‖ ^ 2 ∂μ) + 3 * (V * h ^ 2) + D := by linarith
    _ = _ := by dsimp [A, D]; ring

end Centering

/-- Discrete Gronwall on the unit depth interval. Input forcing is of
order h²; the bound is of order h, uniformly over all layers. -/
theorem auxError_discreteGronwall (u : ℕ → ℝ) {L : ℕ} {h c b : ℝ}
    (hh : 0 < h) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hL : (L : ℝ) * h ≤ 1) (h0 : u 0 ≤ 0)
    (hstep : ∀ n < L, u (n + 1) ≤ (1 + c * h) * u n + b * h ^ 2) :
    ∀ n ≤ L, u n ≤ b * h * Real.exp c := by
  have hinv : ∀ n ≤ L, u n ≤ b * h ^ 2 * (n : ℝ) * Real.exp (c * h * (n : ℝ)) := by
    intro n
    induction n with
    | zero => intro _; simpa using h0
    | succ n ih =>
      intro hn
      have hn' : n ≤ L := Nat.le_trans (Nat.le_succ _) hn
      have hnon : 0 ≤ b * h ^ 2 * (n : ℝ) * Real.exp (c * h * (n : ℝ)) := by
        positivity
      have hA : 0 ≤ 1 + c * h := by positivity
      have hE : 1 + c * h ≤ Real.exp (c * h) := by
        simpa [add_comm] using Real.add_one_le_exp (c * h)
      have hEs : 1 ≤ Real.exp (c * h * ((n : ℝ) + 1)) :=
        (Real.one_le_exp_iff).2 (by positivity)
      push_cast
      calc
        u (n + 1) ≤ (1 + c * h) * u n + b * h ^ 2 := hstep n (Nat.lt_of_succ_le hn)
        _ ≤ (1 + c * h) * (b * h ^ 2 * (n : ℝ) * Real.exp (c * h * (n : ℝ))) +
            b * h ^ 2 := add_le_add (mul_le_mul_of_nonneg_left (ih hn') hA) (le_refl _)
        _ ≤ Real.exp (c * h) * (b * h ^ 2 * (n : ℝ) * Real.exp (c * h * (n : ℝ))) +
            b * h ^ 2 * Real.exp (c * h * ((n : ℝ) + 1)) := by
          exact add_le_add (mul_le_mul_of_nonneg_right hE hnon)
            (by simpa using mul_le_mul_of_nonneg_left hEs (show 0 ≤ b * h ^ 2 by positivity))
        _ = _ := by
          rw [show c * h * ((n : ℝ) + 1) = c * h + c * h * (n : ℝ) by ring, Real.exp_add]
          ring
  intro n hn
  have hnh : (n : ℝ) * h ≤ 1 := by
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (le_of_lt hh)).trans hL
  have he : Real.exp (c * h * (n : ℝ)) ≤ Real.exp c := by
    apply Real.exp_le_exp.mpr
    calc
      c * h * (n : ℝ) = c * ((n : ℝ) * h) := by ring
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left hnh hc
      _ = c := by ring
  calc
    u n ≤ b * h ^ 2 * (n : ℝ) * Real.exp (c * h * (n : ℝ)) := hinv n hn
    _ = (b * h) * ((n : ℝ) * h) * Real.exp (c * h * (n : ℝ)) := by ring
    _ ≤ b * h * 1 * Real.exp c := by gcongr
    _ = _ := by ring

section Sequence

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
variable [InnerProductSpace ℝ E] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Unscaled auxiliary-error bound for every layer, from the local receipts
in (118)–(130). At step size 1/L the second moment is at most
(3V + 4B²) exp(2C + 3C² + 1) / L, at every layer up to L. -/
theorem auxError_secondMoment_le
    {L : ℕ} (hL : 0 < L) {C B V : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hV : 0 ≤ V)
    (e i j k : ℕ → Ω → E)
    (hinit : ∀ᵐ ω ∂μ, e 0 ω = 0)
    (hstep : ∀ n < L, ∀ᵐ ω ∂μ, e (n + 1) ω = e n ω + i n ω + j n ω + k n ω)
    (hi : ∀ n < L, ∀ᵐ ω ∂μ, ‖i n ω‖ ≤ C * (L : ℝ)⁻¹ * ‖e n ω‖)
    (hk : ∀ n < L, ∀ᵐ ω ∂μ, ‖k n ω‖ ≤ B * ((L : ℝ)⁻¹) ^ 2)
    (he : ∀ n ≤ L, Integrable (fun ω => ‖e n ω‖ ^ 2) μ)
    (hj : ∀ n < L, Integrable (fun ω => ‖j n ω‖ ^ 2) μ)
    (hint : ∀ n < L, Integrable (fun ω => ⟪e n ω, j n ω⟫_ℝ) μ)
    (hcross : ∀ n < L, (∫ ω, ⟪e n ω, j n ω⟫_ℝ ∂μ) = 0)
    (hnoise : ∀ n < L, (∫ ω, ‖j n ω‖ ^ 2 ∂μ) ≤ V * ((L : ℝ)⁻¹) ^ 2) :
    ∀ n ≤ L, (∫ ω, ‖e n ω‖ ^ 2 ∂μ) ≤
      (3 * V + 4 * B ^ 2) * Real.exp (2 * C + 3 * C ^ 2 + 1) / (L : ℝ) := by
  have hLr : 0 < (L : ℝ) := by exact_mod_cast hL
  have hdepth : (L : ℝ) * (L : ℝ)⁻¹ ≤ 1 := by simp [ne_of_gt hLr]
  have hunit : (L : ℝ)⁻¹ ≤ 1 := by
    have hge : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    simpa using (inv_le_inv₀ hLr (show 0 < (1 : ℝ) by norm_num)).2 hge
  let u (n : ℕ) : ℝ := ∫ ω, ‖e n ω‖ ^ 2 ∂μ
  have hzero : u 0 ≤ 0 := by
    change (∫ ω, ‖e 0 ω‖ ^ 2 ∂μ) ≤ 0
    have hI : (∫ ω, ‖e 0 ω‖ ^ 2 ∂μ) = ∫ _ : Ω, (0 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hinit] with ω hω
      simp [hω]
    rw [hI, integral_zero]
  have hrec (n : ℕ) (hn : n < L) : u (n + 1) ≤
      (1 + (2 * C + 3 * C ^ 2 + 1) * (L : ℝ)⁻¹) * u n +
        (3 * V + 4 * B ^ 2) * ((L : ℝ)⁻¹) ^ 2 := by
    have hAE : (fun ω => ‖e (n + 1) ω‖ ^ 2) =ᵐ[μ]
        (fun ω => ‖e n ω + i n ω + j n ω + k n ω‖ ^ 2) := by
      filter_upwards [hstep n hn] with ω hω
      rw [hω]
    have hInt := (he (n + 1) (Nat.succ_le_of_lt hn)).congr hAE
    change (∫ ω, ‖e (n + 1) ω‖ ^ 2 ∂μ) ≤ _
    rw [integral_congr_ae hAE]
    exact integral_auxError_norm_sq_le (inv_pos.mpr hLr) hunit hB (hi n hn)
      (hk n hn) (he n hn.le) (hj n hn) (hint n hn) hInt (hcross n hn) (hnoise n hn)
  intro n hn
  convert auxError_discreteGronwall u (inv_pos.mpr hLr) (by positivity)
    (by positivity) hdepth hzero hrec n hn using 1
  rw [div_eq_mul_inv, mul_right_comm]

end Sequence

end CompositionalNetwork
