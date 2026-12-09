import CompositionalNetwork.CLT.CovarianceRiemann
import Mathlib.Analysis.Normed.Lp.PiLp

/-! Apply the Banach Riemann estimate to simultaneous scalar trace tests. -/
namespace CompositionalNetwork
open MeasureTheory Set Finset
open scoped NNReal ENNReal

/-- An L¹ family of scalar evaluations retains its dimension-independent
envelope through the exact two-cap depth Riemann limit. The hypotheses
are the form supplied by finite orthonormal trace tests of cross moments. -/
theorem sum_abs_covariance_riemann_error_le
    {ι : Type*} [Fintype ι] (L : ℕ+) (A : ℝ → ι → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ x ∈ Icc (0 : ℝ) 1, (∑ j, |A x j|) ≤ M) {D : ℝ≥0}
    (hLip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      (∑ j, |A x j - A y j|) ≤ (D : ℝ) * |x - y|)
    {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    (∑ j, |(L.val : ℝ)⁻¹ * (∑ i : Fin L,
        (forcingWeight L i s * forcingWeight L i r) * A (llnDepthGrid L i.castSucc) j) -
      ∫ u in (0 : ℝ)..min s r, A u j|) ≤ (L.val : ℝ)⁻¹ * (M + D) := by
  let P := PiLp 1 (fun _ : ι => ℝ)
  let F (x : ℝ) : P := WithLp.toLp 1 (A x)
  have hFB (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : ‖F x‖ ≤ M := by
    rw [PiLp.norm_eq_of_L1]
    exact hB x hx
  have hFL : LipschitzOnWith D F (Icc (0 : ℝ) 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm, PiLp.norm_eq_of_L1, Real.dist_eq]
    exact hLip x hx y hy
  let q := min s r
  have hQ : q ∈ Icc (0 : ℝ) 1 := ⟨le_min hs.1 hr.1, (min_le_left _ _).trans hs.2⟩
  have hInt : IntervalIntegrable F volume 0 q :=
    ContinuousOn.intervalIntegrable_of_Icc hQ.1 (hFL.continuousOn.mono (Icc_subset_Icc le_rfl hQ.2))
  have hP (j : ι) : (∫ u in 0..q, F u) j = ∫ u in 0..q, A u j :=
    ((PiLp.proj 1 (𝕜 := ℝ) (fun _ : ι => ℝ) j).intervalIntegral_comp_comm hInt).symm
  let a (i : Fin L) : P :=
    (forcingWeight L i s * forcingWeight L i r) • F (llnDepthGrid L i.castSucc)
  have hEval (j : ι) : (∑ i, a i) j =
      ∑ i : Fin L, (forcingWeight L i s * forcingWeight L i r) * A (llnDepthGrid L i.castSucc) j :=
    map_sum (PiLp.proj 1 (𝕜 := ℝ) (fun _ : ι => ℝ) j) a Finset.univ
  have H := norm_weighted_covariance_sum_sub_integral_le L F hM hFB hFL hs hr
  change ‖(L.val : ℝ)⁻¹ • (∑ i, a i) - ∫ u in 0..q, F u‖ ≤ _ at H
  have hNorm (v : P) : ‖v‖ = ∑ j : ι, ‖v j‖ := PiLp.norm_eq_of_L1 v
  rw [hNorm] at H
  have hCoord (j : ι) :
      ((L.val : ℝ)⁻¹ • (∑ i, a i) - ∫ u in 0..q, F u) j =
      (L.val : ℝ)⁻¹ * (∑ i : Fin L,
        (forcingWeight L i s * forcingWeight L i r) * A (llnDepthGrid L i.castSucc) j) -
        ∫ u in (0 : ℝ)..q, A u j := by
    change (L.val : ℝ)⁻¹ * (∑ i, a i) j - (∫ u in 0..q, F u) j = _
    rw [hEval, hP]
  simpa only [Real.norm_eq_abs, hCoord] using H

end CompositionalNetwork
