import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Trace of a centered Hilbert-valued output covariance. This uses
Mathlib's actual covarianceOperator and Parseval, not formal finite-rank
approximations or a finite-dimensional trace convention. -/
namespace CompositionalNetwork.CLT
open MeasureTheory ProbabilityTheory Set TopologicalSpace Filter
open scoped ENNReal InnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Every Hilbert basis in a separable Hilbert space has countable index.
Each basis vector is distinguished by its nearby point in a fixed
countable dense set. -/
theorem countable_hilbertBasis_index [SeparableSpace E] (b : HilbertBasis ι ℝ E) : Countable ι := by
  classical
  obtain ⟨S,hS,hD⟩ := TopologicalSpace.exists_countable_dense E
  have hnear (i : ι) : ∃ v : S, dist (b i) (v : E) < (1:ℝ)/3 := by
    obtain ⟨v,hv,hd⟩ := (Metric.mem_closure_iff.mp (hD (b i))) _ (by norm_num : 0 < (1:ℝ)/3)
    exact ⟨⟨v,hv⟩,hd⟩
  choose v hv using hnear
  letI : Countable S := hS.to_subtype
  suffices h : Function.Injective v from h.countable
  intro i j hvij
  by_contra hij
  have hEq : ⟪b i,b i-b j⟫_ℝ = 1 := by
    rw [inner_sub_right, b.orthonormal.inner_eq_zero hij, sub_zero, real_inner_self_eq_norm_sq,
      b.orthonormal.norm_eq_one, one_pow]
  have hSep : 1 ≤ dist (b i) (b j) := by
    have h := norm_inner_le_norm (𝕜 := ℝ) (b i) (b i-b j)
    rw [hEq, norm_one, b.orthonormal.norm_eq_one, one_mul] at h
    simpa only [dist_eq_norm] using h
  have hj : dist ((v i : S) : E) (b j) < (1:ℝ)/3 := by
    rw [hvij,dist_comm]
    exact hv j
  have hk := (dist_triangle (b i) ((v i : S) : E) (b j)).trans_lt (add_lt_add (hv i) hj)
  linarith only [hk,hSep]

variable [MeasurableSpace E] [BorelSpace E]

/-- The basis-independent positive trace is an actual convergent sum
of diagonal entries; its value is the Hilbert second moment. For a
centered output, the second-moment operator is precisely its covariance K. -/
theorem hasSum_covarianceOperator_diagonal
    (ν : Measure E) [IsProbabilityMeasure ν] [Countable ι]
    (h₂ : MemLp (id : E → E) 2 ν) (b : HilbertBasis ι ℝ E) :
    HasSum (fun i => ⟪covarianceOperator ν (b i),b i⟫_ℝ) (∫ x, ‖x‖^2 ∂ν) := by
  let c (i : ι) := ⟪covarianceOperator ν (b i),b i⟫_ℝ
  let f (i : ι) (x : E) := ⟪b i,x⟫_ℝ^2
  have hD (i : ι) : c i = ∫ x, f i x ∂ν := by
    simp only [c,f,covarianceOperator_inner h₂,pow_two]
  have hInt (i : ι) : Integrable (f i) ν := by
    have hLp : MemLp (fun x : E => ⟪b i,x⟫_ℝ) 2 ν := by simpa only [id_eq] using h₂.const_inner (b i)
    simpa only [f,Real.norm_eq_abs,sq_abs] using hLp.integrable_norm_pow (by decide : 2 ≠ 0)
  have hc0 (i : ι) : 0 ≤ c i := by rw [hD]; exact integral_nonneg (fun x => sq_nonneg _)
  have hM (i : ι) : Measurable (fun x => ENNReal.ofReal (f i x)) :=
    ENNReal.continuous_ofReal.measurable.comp (((continuous_const.inner continuous_id).pow 2).measurable)
  have hSq : Integrable (fun x : E => ‖x‖^2) ν :=
    h₂.integrable_norm_pow (by decide : 2 ≠ 0)
  have hParseval (x : E) : HasSum (fun i => f i x) (‖x‖^2) := by
    simpa only [f,real_inner_comm x,←pow_two,real_inner_self_eq_norm_sq] using
      b.hasSum_inner_mul_inner x x
  have hEN : (∑' i, ENNReal.ofReal (c i)) = ENNReal.ofReal (∫ x, ‖x‖^2 ∂ν) := by
    calc
      _ = ∑' i, ∫⁻ x, ENNReal.ofReal (f i x) ∂ν := by
        apply tsum_congr
        intro i
        rw [hD,ofReal_integral_eq_lintegral_ofReal (hInt i) (Eventually.of_forall fun x => sq_nonneg _)]
      _ = ∫⁻ x, ∑' i, ENNReal.ofReal (f i x) ∂ν :=
        (lintegral_tsum fun i => (hM i).aemeasurable).symm
      _ = ∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂ν := by
        apply lintegral_congr
        intro x
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) (hParseval x).summable,
          (hParseval x).tsum_eq]
      _ = _ := (ofReal_integral_eq_lintegral_ofReal hSq (Eventually.of_forall fun x => sq_nonneg _)).symm
  have hFinite : (∑' i, ENNReal.ofReal (c i)) ≠ ⊤ := by rw [hEN]; exact ENNReal.ofReal_ne_top
  have hSumm : Summable c := by
    simpa only [ENNReal.toReal_ofReal (hc0 _)] using ENNReal.summable_toReal hFinite
  have hEq := congrArg ENNReal.toReal ((ENNReal.ofReal_tsum_of_nonneg hc0 hSumm).trans hEN)
  have hItsNonneg : 0 ≤ ∫ x, ‖x‖^2 ∂ν := integral_nonneg (fun x => sq_nonneg _)
  have hTr : ∑' i, c i = ∫ x, ‖x‖^2 ∂ν := by
    simpa only [ENNReal.toReal_ofReal (tsum_nonneg hc0),ENNReal.toReal_ofReal hItsNonneg] using hEq
  exact hTr ▸ hSumm.hasSum

/-- The actual covariance trace of a centered square-integrable law, in
any orthonormal basis of the separable Hilbert data space. -/
theorem covarianceOperator_trace_eq_secondMoment [SeparableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] (h₂ : MemLp (id : E → E) 2 ν)
    (b : HilbertBasis ι ℝ E) :
    (∑' i, ⟪covarianceOperator ν (b i),b i⟫_ℝ) = ∫ x, ‖x‖^2 ∂ν := by
  letI : Countable ι := countable_hilbertBasis_index b
  exact (hasSum_covarianceOperator_diagonal ν h₂ b).tsum_eq

/-- In the centered case the positive diagonal sum is that of the
actual covariance, not the uncentered second-moment form of a translated law. -/
theorem centered_covarianceOperator_inner_eq_covarianceBilin
    (ν : Measure E) [IsProbabilityMeasure ν] (h₂ : MemLp (id : E → E) 2 ν)
    (hMean : ∫ x, x ∂ν = 0) (x y : E) :
    ⟪covarianceOperator ν x,y⟫_ℝ = covarianceBilin ν x y := by
  rw [covarianceOperator_inner h₂,covarianceBilin_apply h₂]
  simp only [id_eq,hMean,sub_zero]

end CompositionalNetwork.CLT
