import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Width-varying convergence in probability for native initialization laws.
Different widths genuinely live on different finite product spaces. -/
namespace CompositionalNetwork.CLT
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
variable (μ : (n : ℕ) → Measure (Ω n))

/-- The manuscript's convergence in probability permits each width to
have its original finite-product initialization law. -/
def nativeWidthVanishes (r : (n : ℕ) → Ω n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => μ n {a | ε ≤ r n a}) atTop (nhds 0)

theorem nativeWidthVanishes_mono {r s : (n : ℕ) → Ω n → ℝ}
    (h : ∀ n a, r n a ≤ s n a) (hs : nativeWidthVanishes μ s) :
    nativeWidthVanishes μ r := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hs ε hε)
    (fun _ => zero_le _) ?_
  intro n
  exact measure_mono (fun a ha => le_trans ha (h n a))

theorem nativeWidthVanishes_add {r s : (n : ℕ) → Ω n → ℝ}
    (hr : nativeWidthVanishes μ r) (hs : nativeWidthVanishes μ s) :
    nativeWidthVanishes μ (fun n a => r n a+s n a) := by
  intro ε hε
  have hε₂ : 0 < ε/2 := by positivity
  have bound (n : ℕ) :
      μ n {a | ε ≤ r n a+s n a} ≤ μ n {a | ε/2 ≤ r n a}+μ n {a | ε/2 ≤ s n a} := by
    refine (measure_mono (t := {a | ε/2 ≤ r n a} ∪ {a | ε/2 ≤ s n a}) ?_).trans
      (measure_union_le _ _)
    intro a ha
    change ε ≤ r n a+s n a at ha
    change ε/2 ≤ r n a ∨ ε/2 ≤ s n a
    by_contra hn
    push_neg at hn
    linarith [hn.1,hn.2]
  have hT : Tendsto (fun n => μ n {a | ε/2 ≤ r n a}+μ n {a | ε/2 ≤ s n a})
      atTop (nhds 0) := by
    simpa only [zero_add] using (hr (ε/2) hε₂).add (hs (ε/2) hε₂)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT
    (fun _ => zero_le _) bound

theorem nativeWidthVanishes_const_mul {r : (n : ℕ) → Ω n → ℝ}
    (C : ℝ) (hC : 0 < C) (hr : nativeWidthVanishes μ r) :
    nativeWidthVanishes μ (fun n a => C*r n a) := by
  intro ε hε
  have h' (n : ℕ) : {a : Ω n | ε ≤ C*r n a} = {a : Ω n | ε/C ≤ r n a} := by
    ext a
    change (ε ≤ C*r n a) ↔ ε/C ≤ r n a
    rw [div_le_iff₀ hC, mul_comm (r n a)]
  simp_rw [h']
  exact hr _ (div_pos hε hC)

/-- Width-varying Markov after a genuine nonnegative squared-remainder
expectation vanishes. Applies directly to the (287) extreme fourth-moment
payment, with measurability and the true observation probability. -/
theorem nativeWidthVanishes_of_lintegral_sq {r : (n : ℕ) → Ω n → ℝ}
    (h : ∀ n, AEMeasurable (fun a => ENNReal.ofReal ((r n a)^2)) (μ n))
    (hM : Tendsto (fun n => ∫⁻ a, ENNReal.ofReal ((r n a)^2) ∂μ n) atTop (nhds 0)) :
    nativeWidthVanishes μ r := by
  intro ε hε
  let d := ENNReal.ofReal (ε^2)
  have hd0 : d ≠ 0 := by unfold d; simp [hε.ne']
  have hdtop : d ≠ ∞ := ENNReal.ofReal_ne_top
  have hbound (n : ℕ) : μ n {a | ε ≤ r n a} ≤
      (∫⁻ a, ENNReal.ofReal ((r n a)^2) ∂μ n)/d := by
    apply (ENNReal.le_div_iff_mul_le (Or.inl hd0) (Or.inl hdtop)).2
    rw [mul_comm]
    refine (mul_le_mul_right (measure_mono ?_) d).trans (mul_meas_ge_le_lintegral₀ (h n) d)
    intro a ha
    change d ≤ ENNReal.ofReal ((r n a)^2)
    apply ENNReal.ofReal_le_ofReal
    exact (sq_le_sq₀ hε.le (hε.le.trans ha)).2 ha
  have hz : Tendsto (fun n => (∫⁻ a, ENNReal.ofReal ((r n a)^2) ∂μ n)/d)
      atTop (nhds 0) := by
    simpa only [ENNReal.zero_div] using ENNReal.Tendsto.div_const hM (Or.inr hd0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    (fun _ => zero_le _) hbound

end CompositionalNetwork.CLT
