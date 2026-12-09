import CompositionalNetwork.CLT.DyadicGridCompactness
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Probability bound for the countable set of adjacent dyadic edges. -/
namespace CompositionalNetwork
open MeasureTheory Set
open scoped ENNReal

private theorem samplingCard_real_le (n : ℕ) :
    (Fintype.card (samplingGridEdge n):ℝ) ≤ 4*(4:ℝ)^n := by
  rw [card_samplingGridEdge]
  push_cast
  rw [show (4:ℝ) = 2*2 by norm_num, mul_pow]
  have hn : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  nlinarith

/-- The eighth-moment Markov bound for one path increment. -/
theorem measure_sampling_increment_gt {Ω H : Type*} [MeasurableSpace Ω] [MetricSpace H]
    {μ : Measure Ω} {f g : Ω → H} {B u : ℝ} (hu : 0 < u)
    (hi : Integrable (fun a => dist (f a) (g a)^8) μ)
    (hB : ∫ a, dist (f a) (g a)^8 ∂μ ≤ B) :
    μ {a | u < dist (f a) (g a)} ≤ ENNReal.ofReal (B/u^8) := by
  have hu8 : 0 < u^8 := pow_pos hu _
  let v := fun a => ENNReal.ofReal (dist (f a) (g a)^8)
  have hv : AEMeasurable v μ := hi.aemeasurable.ennreal_ofReal
  have hle : {a | u < dist (f a) (g a)} ⊆ {a | ENNReal.ofReal (u^8) ≤ v a} :=
    fun a ha => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hu.le ha.le _)
  have hmk := meas_ge_le_lintegral_div hv
    (ne_of_gt (ENNReal.ofReal_pos.2 hu8)) ENNReal.ofReal_ne_top
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun a => by positivity))] at hmk
  apply (measure_mono hle).trans (hmk.trans ?_)
  rw [ENNReal.ofReal_div_of_pos hu8]
  gcongr

private theorem sampling_edge_geometric_arith (n : ℕ) {M A : ℝ} (hA : 0 < A) :
    (4*(4:ℝ)^n) * (M*((2:ℝ)^n)⁻¹^4/(A*(7/8:ℝ)^n)^8) =
      (4*M/A^8) * ((4:ℝ)*(2⁻¹)^4/(7/8:ℝ)^8)^n := by
  rw [mul_pow, ← inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n 4,
    Nat.mul_comm n 8, pow_mul, pow_mul]
  rw [div_pow (4*(2:ℝ)⁻¹^4) _ n, mul_pow (4:ℝ) _ n]
  field_simp

/-- A common geometric budget for all dyadic edges, uniform in the laws. -/
theorem sampling_bad_edge_bound {I : Type*} {Ω : I → Type*}
    [∀ i, MeasurableSpace (Ω i)] {H : Type*} [MetricSpace H]
    (μ : ∀ i, Measure (Ω i)) (U : ∀ i, Ω i → SamplingSquare → H)
    {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η)
    (hi : ∀ i n (e : samplingGridEdge n),
      Integrable (fun a => dist (U i a (samplingGridEdgeEnds n e).1)
        (U i a (samplingGridEdgeEnds n e).2)^8) (μ i))
    (h8 : ∀ i n (e : samplingGridEdge n),
      (∫ a, dist (U i a (samplingGridEdgeEnds n e).1)
        (U i a (samplingGridEdgeEnds n e).2)^8 ∂μ i) ≤ M*((2:ℝ)^n)⁻¹^4) :
    ∃ A : ℝ, 0 < A ∧ ∀ i,
      μ i (⋃ n, ⋃ e : samplingGridEdge n, {a | A*(7/8:ℝ)^n <
        dist (U i a (samplingGridEdgeEnds n e).1) (U i a (samplingGridEdgeEnds n e).2)})
        ≤ ENNReal.ofReal η := by
  classical
  let q : ℝ := (4:ℝ)*(2⁻¹)^4/(7/8:ℝ)^8
  have hq₀ : 0 ≤ q := by norm_num [q]
  have hq₁ : q < 1 := by norm_num [q]
  let A := max 1 (4*M/(η*(1-q)))
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one hA1
  have hAn : A ≤ A^8 := by
    simpa using (pow_le_pow_right₀ hA1 (show 1 ≤ (8:ℕ) by decide) : A^1 ≤ A^8)
  have hdiv : 4*M/A^8*(1-q)⁻¹ ≤ η := by
    have h := (div_le_iff₀ (mul_pos hη (sub_pos.mpr hq₁))).mp
      ((le_max_right (1:ℝ) (4*M/(η*(1-q)))).trans hAn)
    rw [show 4*M/A^8*(1-q)⁻¹ = 4*M/(A^8*(1-q)) by ring]
    apply (div_le_iff₀ (mul_pos (pow_pos hA _) (sub_pos.mpr hq₁))).2
    convert h using 1
    ring
  refine ⟨A,hA,fun i => ?_⟩
  apply (measure_iUnion_le _).trans
  calc
    _ ≤ ∑' n, ENNReal.ofReal ((4*M/A^8)*q^n) := by
      apply ENNReal.tsum_le_tsum
      intro n
      apply (measure_iUnion_le _).trans
      let b := M*((2:ℝ)^n)⁻¹^4/(A*(7/8:ℝ)^n)^8
      have hb : 0 ≤ b := by dsimp [b]; positivity
      have hed (e : samplingGridEdge n) := measure_sampling_increment_gt
        (show 0 < A*(7/8:ℝ)^n by positivity) (hi i n e) (h8 i n e)
      calc
        _ ≤ ∑' _e : samplingGridEdge n, ENNReal.ofReal b :=
          ENNReal.tsum_le_tsum hed
        _ = ENNReal.ofReal ((Fintype.card (samplingGridEdge n):ℝ)*b) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, tsum_fintype]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          calc
            _ ≤ (4*(4:ℝ)^n)*b := mul_le_mul_of_nonneg_right (samplingCard_real_le n) hb
            _ = _ := sampling_edge_geometric_arith n hA)
    _ = ENNReal.ofReal ((4*M/A^8)*(1-q)⁻¹) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
        ((summable_geometric_of_lt_one hq₀ hq₁).mul_left _)]
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq₁]
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hdiv

end CompositionalNetwork
