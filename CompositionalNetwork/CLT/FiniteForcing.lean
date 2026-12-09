import CompositionalNetwork.LLN.AveragedDepth
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Exact finite Gaussian-forcing inputs of §4.1

The affine depth weight clips the current cell between zero and one.
The covariance of any two scalar evaluations has only the true same-label
diagonal terms. In particular, the same layer's two times or two forward/
adjoint components are not made independent.
-/

namespace CompositionalNetwork
open MeasureTheory ProbabilityTheory Finset InnerProductSpace
open scoped BigOperators ProbabilityTheory InnerProductSpace

/-- The exact piecewise affine interpolation weight of (40). -/
noncomputable def forcingWeight (L : ℕ+) (i : Fin L) (s : ℝ) : ℝ :=
  max 0 (min 1 ((L.val : ℝ) * (s - llnDepthGrid L i.castSucc)))

theorem forcingWeight_nonneg (L : ℕ+) (i : Fin L) (s : ℝ) : 0 ≤ forcingWeight L i s :=
  le_max_left _ _

theorem forcingWeight_le_one (L : ℕ+) (i : Fin L) (s : ℝ) : forcingWeight L i s ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem forcingWeight_eq_zero_of_le (L : ℕ+) (i : Fin L) {s : ℝ}
    (hs : s ≤ llnDepthGrid L i.castSucc) : forcingWeight L i s = 0 := by
  unfold forcingWeight
  exact max_eq_left ((min_le_right _ _).trans
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr hs)))

theorem forcingWeight_eq_one_of_right_le (L : ℕ+) (i : Fin L) {s : ℝ}
    (hs : llnDepthGrid L i.succ ≤ s) : forcingWeight L i s = 1 := by
  have hL : 0 < (L.val : ℝ) := Nat.cast_pos.mpr L.pos
  have h := (llnDepthGrid_succ_sub_castSucc L i).symm.trans_le (sub_le_sub_right hs _)
  unfold forcingWeight
  rw [min_eq_left, max_eq_right zero_le_one]
  have := mul_le_mul_of_nonneg_left h hL.le
  rwa [mul_inv_cancel₀ hL.ne'] at this

theorem forcingWeight_eq_cell (L : ℕ+) (i : Fin L) {s : ℝ}
    (hleft : llnDepthGrid L i.castSucc ≤ s) (hright : s ≤ llnDepthGrid L i.succ) :
    forcingWeight L i s = (L.val : ℝ) * (s - llnDepthGrid L i.castSucc) := by
  have hL : 0 < (L.val : ℝ) := Nat.cast_pos.mpr L.pos
  have h := (sub_le_sub_right hright _).trans_eq (llnDepthGrid_succ_sub_castSucc L i)
  have h' := mul_le_mul_of_nonneg_left h hL.le
  rw [mul_inv_cancel₀ hL.ne'] at h'
  unfold forcingWeight
  rw [min_eq_right h', max_eq_right
    (mul_nonneg hL.le (sub_nonneg.mpr hleft))]

theorem continuous_forcingWeight (L : ℕ+) (i : Fin L) : Continuous (forcingWeight L i) :=
  continuous_const.max (continuous_const.min (continuous_const.mul (continuous_id.sub continuous_const)))

variable {Ω Θ H 𝒯 : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The original normalized piecewise affine depth process (39). The row
can supply the two centered profiles together in their Hilbert direct sum. -/
noncomputable def finiteSamplingField (L : ℕ+) (Ψ : 𝒯 → Fin L → Θ → H)
    (θ : Fin L → Ω → Θ) (t : 𝒯) (s : ℝ) (ω : Ω) : H :=
  (Real.sqrt (L.val : ℝ))⁻¹ •
    ∑ i, forcingWeight L i s • Ψ t i (θ i ω)

section Scalar

variable {ι : Type*} [Fintype ι] {μ : Measure Ω}

/-- Bilinear diagonal covariance of two weighted evaluations with the
same private label per index. It works for non-identically distributed
independent labels and needs no Gaussian or identical-laws premise. -/
theorem integral_weighted_sums_mul_eq_diagonal
    (θ : ι → Ω → Θ) (hθ : ∀ i, Measurable (θ i)) (hInd : iIndepFun θ μ)
    (f g : ι → Θ → ℝ) (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (hf₀ : ∀ i, (∫ ω, f i (θ i ω) ∂μ) = 0)
    (hfg : ∀ i k, Integrable (fun ω => f i (θ i ω) * g k (θ k ω)) μ)
    (u v : ι → ℝ) :
    (∫ ω, (∑ i, u i * f i (θ i ω)) * (∑ k, v k * g k (θ k ω)) ∂μ) =
      ∑ i, (u i * v i) * (∫ ω, f i (θ i ω) * g i (θ i ω) ∂μ) := by
  classical
  let a (i : ι) (ω : Ω) := f i (θ i ω)
  let b (i : ι) (ω : Ω) := g i (θ i ω)
  have hCross (i k : ι) (hk : i ≠ k) : (∫ ω, a i ω * b k ω ∂μ) = 0 := by
    have hInd' := (hInd.indepFun hk).comp (hf i) (hg k)
    have ha : AEStronglyMeasurable (a i) μ := ((hf i).comp (hθ i)).aestronglyMeasurable
    have hb : AEStronglyMeasurable (b k) μ := ((hg k).comp (hθ k)).aestronglyMeasurable
    change (∫ ω, (f i ∘ θ i) ω * (g k ∘ θ k) ω ∂μ) = 0
    rw [hInd'.integral_fun_mul_eq_mul_integral ha hb]
    exact mul_eq_zero.mpr (Or.inl (hf₀ i))
  let F (i k : ι) (ω : Ω) := (u i * v k) * (a i ω * b k ω)
  have hF (i k : ι) : Integrable (F i k) μ := (hfg i k).const_mul (u i * v k)
  have hRw (ω : Ω) : (∑ i, u i * a i ω) * (∑ k, v k * b k ω) = ∑ i, ∑ k, F i k ω := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [F]
    ring
  have hIntegral : (∫ ω, ∑ i, ∑ k, F i k ω ∂μ) =
      ∑ i, ∑ k, ∫ ω, F i k ω ∂μ := by
    have hi (i : ι) : Integrable (fun ω => ∑ k, F i k ω) μ :=
      integrable_finset_sum Finset.univ (fun k _ => hF i k)
    rw [show (∫ ω, ∑ i, ∑ k, F i k ω ∂μ) = ∑ i, ∫ ω, ∑ k, F i k ω ∂μ from
      by simpa only [Finset.sum_apply] using (integral_finset_sum Finset.univ (fun i _ => hi i))]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [Finset.sum_apply] using (integral_finset_sum Finset.univ (fun k _ => hF i k))
  change (∫ ω, (∑ i, u i * a i ω) * (∑ k, v k * b k ω) ∂μ) = _
  simp_rw [hRw]
  rw [hIntegral]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · exact integral_const_mul _ _
  · intro k _ hk
    simp only [F, integral_const_mul, hCross i k (Ne.symm hk), mul_zero]
  · intro h
    exact (h (Finset.mem_univ i)).elim

end Scalar

/-- Exact covariance of the scaled interpolated field, before the depth
Riemann limit. A single label is used in the two factors of each retained
diagonal term, including when the two training times differ. -/
theorem integral_finiteSamplingField_inner_mul_eq
    {μ : Measure Ω} (L : ℕ+) (Ψ : 𝒯 → Fin L → Θ → H)
    (θ : Fin L → Ω → Θ) (hθ : ∀ i, Measurable (θ i)) (hInd : iIndepFun θ μ)
    (t t' : 𝒯) (s r : ℝ) (h k : H)
    (hf : ∀ i, Measurable (fun a => ⟪Ψ t i a, h⟫_ℝ))
    (hg : ∀ i, Measurable (fun a => ⟪Ψ t' i a, k⟫_ℝ))
    (hCenter : ∀ i, (∫ ω, ⟪Ψ t i (θ i ω), h⟫_ℝ ∂μ) = 0)
    (hInt : ∀ i j, Integrable
      (fun ω => ⟪Ψ t i (θ i ω), h⟫_ℝ * ⟪Ψ t' j (θ j ω), k⟫_ℝ) μ) :
    (∫ ω, ⟪finiteSamplingField L Ψ θ t s ω, h⟫_ℝ *
      ⟪finiteSamplingField L Ψ θ t' r ω, k⟫_ℝ ∂μ) =
      (L.val : ℝ)⁻¹ * ∑ i, (forcingWeight L i s * forcingWeight L i r) *
        (∫ ω, ⟪Ψ t i (θ i ω), h⟫_ℝ * ⟪Ψ t' i (θ i ω), k⟫_ℝ ∂μ) := by
  have hDiag := integral_weighted_sums_mul_eq_diagonal θ hθ hInd
    (fun i a => ⟪Ψ t i a, h⟫_ℝ) (fun i a => ⟪Ψ t' i a, k⟫_ℝ)
    hf hg hCenter hInt (fun i => forcingWeight L i s) (fun i => forcingWeight L i r)
  let c : ℝ := (Real.sqrt (L.val : ℝ))⁻¹
  have hc : c * c = (L.val : ℝ)⁻¹ := by
    dsimp only [c]
    rw [← mul_inv, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [finiteSamplingField, real_inner_smul_left, sum_inner]
  change (∫ ω, (c * _) * (c * _) ∂μ) = _
  have hp (ω : Ω) : (c * (∑ i, forcingWeight L i s * ⟪Ψ t i (θ i ω), h⟫_ℝ)) *
      (c * (∑ i, forcingWeight L i r * ⟪Ψ t' i (θ i ω), k⟫_ℝ)) =
    (c * c) * ((∑ i, forcingWeight L i s * ⟪Ψ t i (θ i ω), h⟫_ℝ) *
      (∑ i, forcingWeight L i r * ⟪Ψ t' i (θ i ω), k⟫_ℝ)) := by ring
  simp_rw [hp]
  rw [integral_const_mul, hc, hDiag]

end CompositionalNetwork
