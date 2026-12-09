import CompositionalNetwork.LLN.ParameterCouplingGronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Discrete strict-prefix/suffix estimates and training-time closure in
revised Appendix C.12. The projection from weighted sampling to the
single forcing error remains a separate proof input. -/

namespace CompositionalNetwork.CLT

open MeasureTheory Set
open scoped BigOperators

private theorem depthEnvelope_step {a u v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (hu : u ≤ v) :
    v + a * u ≤ Real.exp a * v := by
  have he : 1 + a ≤ Real.exp a := by simpa only [add_comm] using Real.add_one_le_exp a
  calc
    _ ≤ v + a * v := add_le_add le_rfl (mul_le_mul_of_nonneg_left hu ha)
    _ = (1 + a) * v := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he hv

/-- The cumulative one-sided inequality from the forward fluctuation
comparison; it is not assumed to hold as a difference inequality. -/
theorem strictPrefix_gronwall
    (e : ℕ → ℝ) {L : ℕ} {a b : ℝ} (ha : 0 ≤ a)
    (h₀ : ∀ k ≤ L, 0 ≤ e k)
    (h : ∀ k ≤ L, e k ≤ b + a * ∑ j ∈ Finset.range k, e j) :
    ∀ k ≤ L, e k ≤ b * Real.exp (a * k) := by
  let w (k : ℕ) := b + a * ∑ j ∈ Finset.range k, e j
  have hw (k : ℕ) (hk : k ≤ L) : e k ≤ w k := h k hk
  have hw₀ (k : ℕ) (hk : k ≤ L) : 0 ≤ w k := (h₀ k hk).trans (hw k hk)
  have hW : ∀ k ≤ L, w k ≤ b * Real.exp (a * k) := by
    intro k
    induction k with
    | zero => intro _; simp [w]
    | succ k ih =>
      intro hk
      have hkl : k ≤ L := Nat.le_trans (Nat.le_succ k) hk
      have hs : w (k+1) = w k + a * e k := by
        simp only [w, Finset.sum_range_succ]
        ring
      calc
        w (k + 1) = w k + a * e k := hs
        _ ≤ Real.exp a * w k := depthEnvelope_step ha (hw₀ k hkl) (hw k hkl)
        _ ≤ Real.exp a * (b * Real.exp (a * k)) :=
          mul_le_mul_of_nonneg_left (ih hkl) (Real.exp_nonneg _)
        _ = b * Real.exp (a * (↑(k + 1) : ℝ)) := by
          rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add]
          ring
  exact fun k hk => (hw k hk).trans (hW k hk)

/-- The backward inequality uses only the strict suffix (e(j+1)).
There is no illicit estimate of the form ((1-a)e(k)). -/
theorem strictSuffix_gronwall
    (e : ℕ → ℝ) {L : ℕ} {a b : ℝ} (ha : 0 ≤ a)
    (h₀ : ∀ k ≤ L, 0 ≤ e k)
    (h : ∀ k ≤ L, e k ≤ b + a * ∑ j ∈ Finset.Ico k L, e (j+1)) :
    ∀ k ≤ L, e k ≤ b * Real.exp (a * ((L-k : ℕ) : ℝ)) := by
  let w (k : ℕ) := b + a * ∑ j ∈ Finset.Ico k L, e (j+1)
  have hw (k : ℕ) (hk : k ≤ L) : e k ≤ w k := h k hk
  have hw₀ (k : ℕ) (hk : k ≤ L) : 0 ≤ w k := (h₀ k hk).trans (hw k hk)
  have hW : ∀ r ≤ L, w (L-r) ≤ b * Real.exp (a * r) := by
    intro r
    induction r with
    | zero => intro _; simp [w]
    | succ r ih =>
      intro hr
      let n := L - (r + 1)
      have hn : n < L := by dsimp [n]; omega
      have hn1 : n + 1 = L-r := by dsimp [n]; omega
      have hnl : n + 1 ≤ L := Nat.succ_le_of_lt hn
      have hs : w n = w (n+1) + a * e (n+1) := by
        simp only [w]
        rw [Finset.sum_eq_sum_Ico_succ_bot hn]
        ring
      change w n ≤ _
      calc
        w n = w (n+1) + a * e (n+1) := hs
        _ ≤ Real.exp a * w (n+1) := depthEnvelope_step ha (hw₀ (n+1) hnl) (hw (n+1) hnl)
        _ ≤ Real.exp a * (b * Real.exp (a * r)) := by
          rw [hn1]
          exact mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_nonneg _)
        _ = b * Real.exp (a * (↑(r + 1) : ℝ)) := by
          rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add]
          ring
  intro k hk
  apply (hw k hk).trans
  simpa only [Nat.sub_sub_self hk] using hW (L-k) (Nat.sub_le L k)

/-- Standard integral-to-differential Grönwall, with a zero primitive
initial condition (which is what (281) actually supplies). -/
theorem nonnegativeVolterra_gronwall {q : ℝ → ℝ} (hq : Continuous q)
    {T A ε : ℝ} (hT : 0 ≤ T) (hA : 0 ≤ A)
    (hQ : ∀ t ∈ Icc 0 T, q t ≤ A * ∫ r in 0..t, q r + ε) :
    ∀ t ∈ Icc 0 T, q t ≤ ε * (Real.exp (A * t) - 1) := by
  let f (r : ℝ) := q r + ε
  let w (t : ℝ) := A * ∫ r in 0..t, f r
  have hf : Continuous f := hq.add continuous_const
  have hd (t : ℝ) : HasDerivAt w (A * f t) t := by
    have hPrim : HasDerivAt (fun u => ∫ r in 0..u, f r) (f t) t :=
      intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
        hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
    exact hPrim.const_mul A
  have hc : Continuous w := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have h₀ : w 0 = 0 := by simp [w]
  have hD : ∀ t ∈ Ioo 0 T, A * f t ≤ A * (w t + ε) := by
    intro t ht
    exact mul_le_mul_of_nonneg_left (add_le_add (hQ t (Ioo_subset_Icc_self ht)) le_rfl) hA
  intro t ht
  exact (hQ t ht).trans
    (parameterCoupling_scalar_gronwall hT hc.continuousOn h₀ (fun r _ => hd r) hD t ht)

/-- Exact triangular closure (290)–(293) after the two grid comparisons
are inserted. The constant is independent of the number of layers and
all sampling realizations. -/
theorem triangularComparison_sup_le
    {q g h : ℝ → ℝ} (hq : Continuous q) (hg : Continuous g) (hh : Continuous h)
    {T C Cg Ch ε : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) (hCg : 0 ≤ Cg) (hCh : 0 ≤ Ch) (hε : 0 ≤ ε)
    (hG : ∀ t ∈ Icc 0 T, g t ≤ Cg * (q t + ε))
    (hH : ∀ t ∈ Icc 0 T, h t ≤ Ch * (q t + ε))
    (hQ : ∀ t ∈ Icc 0 T, q t ≤ C * ∫ r in 0..t, q r + g r + h r + ε) :
    ∀ t ∈ Icc 0 T,
      q t + g t + h t ≤ ((1 + Cg + Ch) * Real.exp (C * (1 + Cg + Ch) * T)) * ε := by
  let K := 1 + Cg + Ch
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hA : 0 ≤ C * K := mul_nonneg hC hK
  have hQ' : ∀ t ∈ Icc 0 T, q t ≤ (C * K) * ∫ r in 0..t, q r + ε := by
    intro t ht
    have hc₁ : Continuous (fun r => q r + g r + h r + ε) :=
      ((hq.add hg).add hh).add continuous_const
    have hc₂ : Continuous (fun r => K * (q r + ε)) := continuous_const.mul (hq.add continuous_const)
    have hi := intervalIntegral.integral_mono_on (μ := volume) ht.1 (hc₁.intervalIntegrable 0 t)
      (hc₂.intervalIntegrable 0 t) (fun r hr => by
        have hr' : r ∈ Icc (0 : ℝ) T := ⟨hr.1, hr.2.trans ht.2⟩
        calc
          _ ≤ q r + (Cg * (q r + ε)) + (Ch * (q r + ε)) + ε :=
            add_le_add (add_le_add (add_le_add le_rfl (hG r hr')) (hH r hr')) le_rfl
          _ = _ := by dsimp [K]; ring)
    rw [intervalIntegral.integral_const_mul] at hi
    exact (hQ t ht).trans ((mul_le_mul_of_nonneg_left hi hC).trans_eq (by ring))
  intro t ht
  have hqE := nonnegativeVolterra_gronwall hq hT hA hQ' t ht
  have hExp : Real.exp ((C * K) * t) ≤ Real.exp ((C * K) * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hA)
  calc
    _ ≤ q t + Cg * (q t + ε) + Ch * (q t + ε) :=
      add_le_add (add_le_add le_rfl (hG t ht)) (hH t ht)
    _ = K * (q t + ε) - ε := by dsimp [K]; ring
    _ ≤ K * (ε * Real.exp ((C * K) * t)) :=
      (sub_le_self _ hε).trans (mul_le_mul_of_nonneg_left (by linarith only [hqE]) hK)
    _ ≤ K * (ε * Real.exp ((C * K) * T)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp hε) hK
    _ = _ := by ring

end CompositionalNetwork.CLT
