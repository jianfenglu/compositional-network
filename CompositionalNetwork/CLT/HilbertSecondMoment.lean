import CompositionalNetwork.CLT.DiscreteSamplingCovariance
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! Whole Hilbert second moments without finite-dimensional truncation. -/
namespace CompositionalNetwork
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped InnerProductSpace ProbabilityTheory

variable {Ω H : Type*}
variable [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- Independence kills an entire Hilbert cross term, not only a
finite-dimensional projection. Fubini is justified by the product of
the two integrated norms. -/
theorem integral_hilbert_inner_eq_zero_of_indepFun
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → H}
    (hX : Measurable X) (hY : Measurable Y) (hi : IndepFun X Y μ)
    (hXi : Integrable X μ) (hYi : Integrable Y μ)
    (hY0 : (∫ ω, Y ω ∂μ) = 0) :
    (∫ ω, ⟪X ω, Y ω⟫_ℝ ∂μ) = 0 := by
  let P := μ.map X
  let Q := μ.map Y
  let f : H × H → ℝ := fun xy => ⟪xy.1, xy.2⟫_ℝ
  have hF : Measurable f := (continuous_fst.inner continuous_snd).measurable
  have hPI : Integrable (fun x : H => x) P := (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).2 hXi
  have hQI : Integrable (fun x : H => x) Q := (integrable_map_measure aestronglyMeasurable_id hY.aemeasurable).2 hYi
  have hInt : Integrable f (P.prod Q) := by
    apply (hPI.norm.mul_prod hQI.norm).mono hF.aestronglyMeasurable
    exact Eventually.of_forall fun xy => (norm_inner_le_norm _ _).trans_eq
      (by rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))])
  have hQ0 : (∫ y, y ∂Q) = 0 := (integral_map hY.aemeasurable aestronglyMeasurable_id).trans hY0
  have hPXY : μ.map (fun ω => (X ω, Y ω)) = P.prod Q :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hi
  change (∫ ω, f (X ω, Y ω) ∂μ) = 0
  rw [← integral_map (hX.prodMk hY).aemeasurable hF.aestronglyMeasurable, hPXY,
    integral_prod f hInt]
  have hRow (x : H) : (∫ y, f (x,y) ∂Q) = 0 := by
    change (∫ y, ⟪x,y⟫_ℝ ∂Q) = 0
    rw [integral_inner hQI, hQ0, inner_zero_right]
  simp only [hRow, integral_zero]

/-- Exact Hilbert sum variance of independent centered square-integrable
bounded rows. The integral of the entire squared norm diagonalizes. -/
theorem integral_norm_sum_sq_eq_sum_integral_norm_sq
    {ι : Type*} [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ι → Ω → H) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ M)
    (h0 : ∀ i, (∫ ω, X i ω ∂μ) = 0) :
    (∫ ω, ‖∑ i, X i ω‖ ^ 2 ∂μ) = ∑ i, ∫ ω, ‖X i ω‖ ^ 2 ∂μ := by
  classical
  let f (i j : ι) (ω : Ω) := ⟪X i ω, X j ω⟫_ℝ
  have hiX (i : ι) : Integrable (X i) μ :=
    Integrable.of_bound (hX i).aestronglyMeasurable M (hb i)
  have hInt (i j : ι) : Integrable (f i j) μ := by
    apply Integrable.of_bound ((hX i).aestronglyMeasurable.inner
      (hX j).aestronglyMeasurable) (M * M)
    filter_upwards [hb i, hb j] with ω hwi hwj
    exact (norm_inner_le_norm _ _).trans (mul_le_mul hwi hwj (norm_nonneg _) hM)
  have hExp (ω : Ω) : ‖∑ i, X i ω‖ ^ 2 = ∑ i, ∑ j, f i j ω := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun i _ => inner_sum _ _ _
  simp_rw [hExp]
  rw [show (∫ ω, ∑ i, ∑ j, f i j ω ∂μ) = ∑ i, ∫ ω, ∑ j, f i j ω ∂μ from
    integral_finset_sum Finset.univ fun i _ => integrable_finset_sum Finset.univ fun j _ => hInt i j]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (∫ ω, ∑ j, f i j ω ∂μ) = ∑ j, ∫ ω, f i j ω ∂μ from
    integral_finset_sum Finset.univ fun j _ => hInt i j]
  rw [Finset.sum_eq_single i]
  · exact integral_congr_ae (Eventually.of_forall fun ω => real_inner_self_eq_norm_sq _)
  · intro j _ hij
    exact integral_hilbert_inner_eq_zero_of_indepFun (hX i) (hX j) (hi.indepFun hij.symm)
      (hiX i) (hiX j) (h0 j)
  · simp

end CompositionalNetwork
