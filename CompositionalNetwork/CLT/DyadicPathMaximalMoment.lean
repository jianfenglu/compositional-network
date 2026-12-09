import CompositionalNetwork.CLT.DyadicPathTightness
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Integrating the same square-grid bounds gives a true maximal eighth
moment, not just high-probability compact containment. -/
namespace CompositionalNetwork
open MeasureTheory Filter Set
open scoped ENNReal

private theorem samplingGridEdge_card_le (n : ℕ) :
    (Fintype.card (samplingGridEdge n):ℝ) ≤ 4*(4:ℝ)^n := by
  rw [card_samplingGridEdge]
  push_cast
  rw [show (4:ℝ) = 2*2 by norm_num, mul_pow]
  have hn : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  nlinarith

private theorem dist_samplingSquare_zero_le (x : SamplingSquare) :
    dist x ((0,0) : SamplingSquare) ≤ 1 := by
  rw [Prod.dist_eq,max_le_iff]
  have h (t : unitInterval) : dist t 0 ≤ 1 := by
    change |(t:ℝ)-0| ≤ 1
    rw [sub_zero,abs_of_nonneg t.property.1]
    exact t.property.2
  exact ⟨h x.1,h x.2⟩

private theorem samplingGrid_sup_le
    {H : Type*} [NormedAddCommGroup H] (f : C(SamplingSquare,H))
    (h0 : f (0,0) = 0) {A : ℝ} (hA : 0 ≤ A)
    (he : ∀ n (e : samplingGridEdge n),
      dist (f (samplingGridEdgeEnds n e).1) (f (samplingGridEdgeEnds n e).2) ≤ A*(7/8:ℝ)^n) :
    ‖f‖ ≤ 30*A := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  have h := dist_le_of_samplingGrid_edges f.continuous
    (r:=7/8) (by norm_num) (by norm_num) (A:=2*A)
    (fun n i j hij => by
      have hh := dist_le_of_samplingGrid_adjacent_edges f n
        (mul_nonneg hA (pow_nonneg (show 0 ≤ (7/8:ℝ) by norm_num) n)) (he n) i j hij
      simpa only [mul_assoc] using hh)
    0 x (0,0) (by simpa only [pow_zero,inv_one] using dist_samplingSquare_zero_le x)
  rw [h0,dist_zero_right] at h
  exact h.trans_eq (by norm_num; ring)

/-- The normalized eighth-power envelope is summable over all neighboring
edges. In particular no path-space compactness or Gaussian limit is
used in the maximal moment estimate. -/
theorem lintegral_pow_eight_norm_samplingPath_le
    {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [MeasurableSpace C(SamplingSquare,H)] [BorelSpace C(SamplingSquare,H)]
    (ν : Measure Ω) (U : Ω → C(SamplingSquare,H)) (hU : Measurable U)
    (h0 : ∀ a, U a (0,0) = 0) {M : ℝ} (hM : 0 ≤ M)
    (hi : ∀ n (e : samplingGridEdge n),
      Integrable (fun a => dist (U a (samplingGridEdgeEnds n e).1)
        (U a (samplingGridEdgeEnds n e).2)^8) ν)
    (h8 : ∀ n (e : samplingGridEdge n),
      (∫ a, dist (U a (samplingGridEdgeEnds n e).1)
        (U a (samplingGridEdgeEnds n e).2)^8 ∂ν) ≤ M*((2:ℝ)^n)⁻¹^4) :
    (∫⁻ a, ENNReal.ofReal (‖U a‖^8) ∂ν) ≤
      ENNReal.ofReal (30^8*(4*M/(1-(4:ℝ)*(2⁻¹)^4/(7/8:ℝ)^8))) := by
  let r : ℝ := 7/8
  let q : ℝ := (4:ℝ)*(2⁻¹)^4/r^8
  have hr : 0 < r := by norm_num [r]
  have hq₀ : 0 ≤ q := by norm_num [q,r]
  have hq₁ : q < 1 := by norm_num [q,r]
  let d (n : ℕ) (e : samplingGridEdge n) (a : Ω) :=
    dist (U a (samplingGridEdgeEnds n e).1) (U a (samplingGridEdgeEnds n e).2)
  let g (n : ℕ) (e : samplingGridEdge n) (a : Ω) :=
    ENNReal.ofReal (d n e a^8/(r^n)^8)
  let Z (a : Ω) := ∑' n, ∑' e : samplingGridEdge n, g n e a
  have hg (n : ℕ) (e : samplingGridEdge n) : Measurable (g n e) := by
    apply Measurable.ennreal_ofReal
    have hc : Continuous (fun f : C(SamplingSquare,H) =>
      dist (f (samplingGridEdgeEnds n e).1) (f (samplingGridEdgeEnds n e).2)) :=
      (continuous_eval_const _).dist (continuous_eval_const _)
    exact (((hc.measurable.comp hU).pow_const _).div_const _)
  have hZ : Measurable Z := Measurable.ennreal_tsum (fun n => Measurable.ennreal_tsum (hg n))
  have hZInt : (∫⁻ a, Z a ∂ν) ≤ ENNReal.ofReal (4*M/(1-q)) := by
    change (∫⁻ a, ∑' n, ∑' e : samplingGridEdge n, g n e a ∂ν) ≤ _
    rw [lintegral_tsum (fun n => (Measurable.ennreal_tsum (hg n)).aemeasurable)]
    simp_rw [lintegral_tsum (fun e => (hg _ e).aemeasurable)]
    have hb (n : ℕ) (e : samplingGridEdge n) :
        (∫⁻ a, g n e a ∂ν) ≤ ENNReal.ofReal (M*((2:ℝ)^n)⁻¹^4/(r^n)^8) := by
      rw [← ofReal_integral_eq_lintegral_ofReal ((hi n e).div_const ((r^n)^8))
        (Eventually.of_forall (fun _ => div_nonneg (pow_nonneg dist_nonneg _) (by positivity)))]
      exact ENNReal.ofReal_le_ofReal (by rw [integral_div]; gcongr; exact h8 n e)
    have hsum (n : ℕ) :
        (∑' e : samplingGridEdge n, ∫⁻ a, g n e a ∂ν) ≤ ENNReal.ofReal (4*M*q^n) := by
      let b := M*((2:ℝ)^n)⁻¹^4/(r^n)^8
      have hb₀ : 0 ≤ b := by dsimp [b]; positivity
      calc
        _ ≤ ∑' _ : samplingGridEdge n, ENNReal.ofReal b := ENNReal.tsum_le_tsum (hb n)
        _ = ENNReal.ofReal ((Fintype.card (samplingGridEdge n):ℝ)*b) := by
          rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,tsum_fintype]
          simp only [Finset.sum_const, Finset.card_univ,nsmul_eq_mul]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          calc
            _ ≤ (4*(4:ℝ)^n)*b := mul_le_mul_of_nonneg_right (samplingGridEdge_card_le n) hb₀
            _ = _ := by
              dsimp [q,b]
              rw [← inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n 4, Nat.mul_comm n 8,
                pow_mul, pow_mul, div_pow (4*(2:ℝ)⁻¹^4) _ n, mul_pow (4:ℝ) _ n]
              field_simp)
    apply (ENNReal.tsum_le_tsum hsum).trans_eq
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      ((summable_geometric_of_lt_one hq₀ hq₁).mul_left _), tsum_mul_left,
      tsum_geometric_of_lt_one hq₀ hq₁, div_eq_mul_inv]
  have hZfinite : ∫⁻ a, Z a ∂ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZInt
  have hpoint : ∀ᵐ a ∂ν, ENNReal.ofReal (‖U a‖^8) ≤ ENNReal.ofReal (30^8) * Z a := by
    filter_upwards [ae_lt_top hZ hZfinite] with a ha
    let z := (Z a).toReal
    let A := z^(1/8:ℝ)
    have hz : 0 ≤ z := ENNReal.toReal_nonneg
    have hA : 0 ≤ A := Real.rpow_nonneg hz _
    have hEq : A^8 = z := by
      change (z^(1/8:ℝ))^8 = z
      rw [← Real.rpow_natCast, ← Real.rpow_mul hz]
      norm_num
    have hE (n : ℕ) (e : samplingGridEdge n) : d n e a ≤ A*r^n := by
      have hb : g n e a ≤ Z a :=
        (ENNReal.le_tsum (f:=fun j : samplingGridEdge n => g n j a) e).trans
          (ENNReal.le_tsum (f:=fun j => ∑' k : samplingGridEdge j, g j k a) n)
      have hc := ENNReal.toReal_mono ha.ne hb
      have hd0 : 0 ≤ d n e a^8/(r^n)^8 := by
        dsimp [d]
        positivity
      change (ENNReal.ofReal (d n e a^8/(r^n)^8)).toReal ≤ z at hc
      rw [ENNReal.toReal_ofReal hd0] at hc
      apply (pow_le_pow_iff_left₀ (by dsimp [d]; positivity)
        (mul_nonneg hA (pow_nonneg hr.le _)) (by decide : (8:ℕ) ≠ 0)).1
      rw [mul_pow,hEq]
      exact (div_le_iff₀ (pow_pos (pow_pos hr n) 8)).mp hc
    calc
      _ ≤ ENNReal.ofReal ((30*A)^8) := ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) (samplingGrid_sup_le (U a) (h0 a) hA hE) _)
      _ = _ := by rw [mul_pow,hEq,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_toReal ha.ne]
  apply (lintegral_mono_ae hpoint).trans
  rw [lintegral_const_mul _ hZ, ENNReal.ofReal_mul (by norm_num)]
  exact mul_le_mul_right hZInt _

end CompositionalNetwork
