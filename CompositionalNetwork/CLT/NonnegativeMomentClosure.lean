import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Bounded clipping in the probability-law formulation of the second-moment
step. The scalar variable here is already the squared prediction norm. -/
namespace CompositionalNetwork
open Filter MeasureTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

private def momentClip (b : ℝ≥0) : ℝ≥0 →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => min x b, continuous_id.min continuous_const⟩ (b : ℝ)
    (fun x y => by
      change dist (min x b) (min y b) ≤ (b : ℝ)
      rw [NNReal.dist_eq]
      push_cast
      exact abs_sub_le_iff.2 ⟨by
        exact (sub_le_self _ (by positivity)).trans (min_le_right _ _),
        by exact (sub_le_self _ (by positivity)).trans (min_le_right _ _)⟩)

private theorem momentClip_apply (b x : ℝ≥0) : momentClip b x = min x b := rfl

private theorem moment_tail_bound (P : ProbabilityMeasure ℝ≥0)
    (b : ℝ≥0) (hb : 0 < b) (C : ℝ≥0)
    (hC : (∫⁻ x : ℝ≥0, (x : ℝ≥0∞)^2 ∂(P : Measure ℝ≥0)) ≤ (C : ℝ≥0∞)) :
    (∫⁻ x : ℝ≥0, (x : ℝ≥0∞) ∂(P : Measure ℝ≥0)) ≤
      (∫⁻ x : ℝ≥0, (momentClip b x : ℝ≥0∞) ∂(P : Measure ℝ≥0)) +
      ((C / b : ℝ≥0) : ℝ≥0∞) := by
  have hpt (x : ℝ≥0) : (x : ℝ≥0∞) ≤ (momentClip b x : ℝ≥0∞) +
      ((x ^ 2 / b : ℝ≥0) : ℝ≥0∞) := by
    rw [momentClip_apply, ← ENNReal.coe_add, ENNReal.coe_le_coe]
    by_cases hx : x ≤ b
    · rw [min_eq_left hx]; exact le_self_add
    · have hxb := le_of_lt (lt_of_not_ge hx)
      have hx' : x ≤ x^2/b := (le_div_iff₀ hb).2 (by
        rw [pow_two]; gcongr)
      exact hx'.trans le_add_self
  calc
    (∫⁻ x : ℝ≥0, (x : ℝ≥0∞) ∂(P : Measure ℝ≥0)) ≤
        ∫⁻ x : ℝ≥0, (momentClip b x : ℝ≥0∞) + ((x^2/b : ℝ≥0) : ℝ≥0∞)
          ∂(P : Measure ℝ≥0) := lintegral_mono hpt
    _ = (∫⁻ x : ℝ≥0, (momentClip b x : ℝ≥0∞) ∂(P : Measure ℝ≥0)) +
          ((b⁻¹ : ℝ≥0) : ℝ≥0∞) *
            (∫⁻ x : ℝ≥0, (x : ℝ≥0∞)^2 ∂(P : Measure ℝ≥0)) := by
      have hm : Measurable (fun x : ℝ≥0 => (momentClip b x : ℝ≥0∞)) :=
        (ENNReal.continuous_coe.comp (momentClip b).continuous).measurable
      rw [lintegral_add_left hm]
      simp only [div_eq_inv_mul, ENNReal.coe_mul, ENNReal.coe_pow]
      have hm2 : Measurable (fun x : ℝ≥0 => (x : ℝ≥0∞)^2) := by
        simp only [← ENNReal.coe_pow]
        exact (ENNReal.continuous_coe.comp (continuous_id.pow 2)).measurable
      rw [lintegral_const_mul _ hm2]
    _ ≤ _ := by
      rw [div_eq_inv_mul, ENNReal.coe_mul]
      gcongr

private theorem momentClip_lintegral_iSup (P : ProbabilityMeasure ℝ≥0) :
    (∫⁻ x : ℝ≥0, (x : ℝ≥0∞) ∂(P : Measure ℝ≥0)) =
      ⨆ n : ℕ, ∫⁻ x : ℝ≥0, (momentClip n x : ℝ≥0∞) ∂(P : Measure ℝ≥0) := by
  have hm (n : ℕ) : Measurable (fun x : ℝ≥0 => (momentClip n x : ℝ≥0∞)) :=
    (ENNReal.continuous_coe.comp (momentClip n).continuous).measurable
  have hmono : Monotone (fun n : ℕ => fun x : ℝ≥0 => (momentClip n x : ℝ≥0∞)) := by
    intro n m h x
    simpa only [momentClip_apply, ENNReal.coe_le_coe] using
      min_le_min_left x (Nat.cast_le.mpr h : (n : ℝ≥0) ≤ m)
  rw [← lintegral_iSup hm hmono]
  congr 1
  ext x
  apply le_antisymm
  · obtain ⟨n, hn⟩ := exists_nat_ge x
    apply le_iSup_of_le n
    simp [momentClip_apply, min_eq_left hn]
  · apply iSup_le
    intro n
    simpa only [momentClip_apply, ENNReal.coe_le_coe] using
      min_le_left x (n : ℝ≥0)

/-- Uniform squared moments of a nonnegative observation suffice to pass its
mean through weak convergence. Apply to squared prediction variability. -/
theorem tendsto_nonnegative_mean_of_uniform_square
    (Q : ℕ → ProbabilityMeasure ℝ≥0) (ν : ProbabilityMeasure ℝ≥0)
    (hQ : Tendsto Q atTop (𝓝 ν)) (C : ℝ≥0)
    (hC : ∀ n, (∫⁻ x : ℝ≥0, (x : ℝ≥0∞)^2 ∂(Q n : Measure ℝ≥0)) ≤ (C : ℝ≥0∞)) :
    Tendsto (fun n => ∫⁻ x : ℝ≥0, (x : ℝ≥0∞) ∂(Q n : Measure ℝ≥0))
      atTop (𝓝 (∫⁻ x : ℝ≥0, (x : ℝ≥0∞) ∂(ν : Measure ℝ≥0))) := by
  have hclip (b : ℝ≥0) := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hQ)
    (momentClip b)
  have hle (P : ProbabilityMeasure ℝ≥0) (b : ℝ≥0) :
      (∫⁻ x : ℝ≥0, (momentClip b x : ℝ≥0∞) ∂(P : Measure ℝ≥0)) ≤
        ∫⁻ x : ℝ≥0, (x : ℝ≥0∞) ∂(P : Measure ℝ≥0) :=
    lintegral_mono fun x => ENNReal.coe_le_coe.mpr (by rw [momentClip_apply]; exact min_le_left _ _)
  apply tendsto_order.2
  constructor
  · intro a ha
    rw [momentClip_lintegral_iSup] at ha
    obtain ⟨b,hb⟩ := lt_iSup_iff.mp ha
    exact ((hclip b).eventually_const_lt hb).mono fun n hn => hn.trans_le (hle (Q n) b)
  · intro a ha
    let v := ∫⁻ x : ℝ≥0, (x : ℝ≥0∞) ∂(ν : Measure ℝ≥0)
    have hsmall : Tendsto (fun n : ℕ => (((C / (n : ℝ≥0)) : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.coe_zero] using
        (ENNReal.continuous_coe.continuousAt (x:=0)).tendsto.comp
          (tendsto_const_div_atTop_nhds_zero_nat C)
    have hs : Tendsto (fun n : ℕ => v + (((C / (n : ℝ≥0)) : ℝ≥0) : ℝ≥0∞))
        atTop (𝓝 v) := by simpa only [add_zero] using (tendsto_const_nhds (x:=v)).add hsmall
    obtain ⟨b,hb,hba⟩ := (((eventually_gt_atTop (0 : ℕ))).and
      (hs.eventually_lt_const ha)).exists
    have hb' : 0 < (b : ℝ≥0) := Nat.cast_pos.mpr hb
    have hbc : (∫⁻ x : ℝ≥0, (momentClip b x : ℝ≥0∞) ∂(ν : Measure ℝ≥0)) +
        ((C / (b : ℝ≥0) : ℝ≥0) : ℝ≥0∞) < a := (add_le_add_left (hle ν b) _).trans_lt hba
    have ht := (hclip b).add (tendsto_const_nhds (x:=((C / (b : ℝ≥0) : ℝ≥0) : ℝ≥0∞)))
    exact (ht.eventually_lt_const hbc).mono fun n hn =>
      (moment_tail_bound (Q n) b hb' C (hC n)).trans_lt hn

end CompositionalNetwork

