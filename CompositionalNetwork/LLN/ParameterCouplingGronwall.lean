module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The continuous-time LLN comparison, Appendix B.4
The initialization expectation is differentiated before summing over
layers. A differential inequality on the open time interval suffices:
continuity puts the true common initialization at the closed endpoint.
-/

@[expose] public section

open MeasureTheory Set Filter InnerProductSpace
open scoped InnerProductSpace Topology

namespace CompositionalNetwork

/-- Scalar comparison for (165), including the true endpoint (t=0).
No differentiability outside the training interval is assumed. -/
theorem parameterCoupling_scalar_gronwall
    {A A' : ℝ → ℝ} {T C ε : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (h0 : A 0 = 0)
    (hD : ∀ t ∈ Ioo 0 T, HasDerivAt A (A' t) t)
    (hDiff : ∀ t ∈ Ioo 0 T, A' t ≤ C * (A t + ε))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    A t ≤ ε * (Real.exp (C * t) - 1) := by
  let F (t : ℝ) := Real.exp (-(C * t)) * (A t + ε)
  let F' (t : ℝ) := Real.exp (-(C * t)) * (A' t - C * (A t + ε))
  have hFc : ContinuousOn F (Icc 0 T) :=
    ((continuous_const.mul continuous_id).neg.rexp.continuousOn).mul (hA.add continuousOn_const)
  have hFD (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt F (F' t) t := by
    have hd : HasDerivAt (fun u : ℝ => Real.exp (-(C * u)))
        (-C * Real.exp (-(C * t))) t := by
      simpa only [id_eq, mul_one, neg_mul, mul_comm] using
        ((((hasDerivAt_id t).const_mul C).neg).exp)
    convert hd.mul ((hD t ht).add_const ε) using 1
    dsimp [F']
    ring
  have hAnti : AntitoneOn F (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hFc
    · intro s hs
      rw [interior_Icc] at hs
      exact (hFD s hs).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (sub_nonpos.mpr (hDiff s hs))
  have hb := hAnti ⟨le_rfl, hT⟩ ht ht.1
  change Real.exp (-(C * t)) * (A t + ε) ≤ Real.exp (-(C * 0)) * (A 0 + ε) at hb
  simp only [mul_zero, neg_zero, Real.exp_zero, h0, zero_add, one_mul] at hb
  have H := mul_le_mul_of_nonneg_left hb (Real.exp_nonneg (C * t))
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at H
  linarith only [H, show ε * (Real.exp (C * t) - 1) = Real.exp (C * t) * ε - ε by ring]

variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Differentiate the actual squared layer difference under the
initialization law. The common almost-everywhere event covers every time.
Deterministic path and velocity bounds dominate the derivative. -/
theorem parameterCoupling_squareExpectation_calculus
    (ξ : Measure Ω) [IsProbabilityMeasure ξ] {T M V : ℝ}
    (hM : 0 ≤ M)
    (e v : ℝ → Ω → E)
    (hE : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (e t) ξ)
    (hV : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (v t) ξ)
    (hPath : ∀ᵐ ω ∂ξ, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun u => e u ω) (v t ω) (Icc 0 T) t ∧
      ‖e t ω‖ ≤ M ∧ ‖v t ω‖ ≤ V) :
    ContinuousOn (fun t => ∫ ω, ‖e t ω‖ ^ 2 ∂ξ) (Icc 0 T) ∧
    ∀ t ∈ Ioo 0 T,
      Integrable (fun ω => 2 * ⟪e t ω, v t ω⟫_ℝ) ξ ∧
      HasDerivAt (fun t => ∫ ω, ‖e t ω‖ ^ 2 ∂ξ)
        (∫ ω, 2 * ⟪e t ω, v t ω⟫_ℝ ∂ξ) t := by
  let F (t : ℝ) (ω : Ω) := ‖e t ω‖ ^ 2
  let G (t : ℝ) (ω : Ω) := 2 * ⟪e t ω, v t ω⟫_ℝ
  have hFm (t : ℝ) (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (F t) ξ :=
    (continuous_norm.pow 2).comp_aestronglyMeasurable (hE t ht)
  have hGm (t : ℝ) (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (G t) ξ :=
    ((continuous_const.mul continuous_id) : Continuous (fun a : ℝ => 2 * a))
      |>.comp_aestronglyMeasurable ((hE t ht).inner (hV t ht))
  have hFbd (t : ℝ) (ht : t ∈ Icc 0 T) : ∀ᵐ ω ∂ξ, ‖F t ω‖ ≤ M ^ 2 := by
    filter_upwards [hPath] with ω hw
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hw t ht).2.1 2
  have hGbd : ∀ᵐ ω ∂ξ, ∀ t ∈ Ioo 0 T, ‖G t ω‖ ≤ (2 * M * V) := by
    filter_upwards [hPath] with ω hw
    intro t ht
    have hb := hw t (Ioo_subset_Icc_self ht)
    change |2 * ⟪e t ω, v t ω⟫_ℝ| ≤ _
    rw [abs_mul, abs_two]
    exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity : (0 : ℝ) ≤ 2)).trans
      (by rw [mul_assoc (2 : ℝ) M V]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hb.2.1 hb.2.2 (norm_nonneg _) hM) (by positivity : (0 : ℝ) ≤ 2))
  have hFI (t : ℝ) (ht : t ∈ Icc 0 T) : Integrable (F t) ξ :=
    Integrable.of_bound (hFm t ht) _ (hFbd t ht)
  constructor
  · apply continuousOn_of_dominated (bound := fun _ => M ^ 2) hFm hFbd (integrable_const _)
    filter_upwards [hPath] with ω hw
    have hω : ContinuousOn (fun t => e t ω) (Icc 0 T) :=
      fun t ht => (hw t ht).1.continuousWithinAt
    exact hω.norm.pow 2
  · intro t ht
    have hs : Ioo (0 : ℝ) T ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
    exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
      hs (Eventually.mono hs (fun u hu => hFm u (Ioo_subset_Icc_self hu)))
      (hFI t (Ioo_subset_Icc_self ht)) (hGm t (Ioo_subset_Icc_self ht))
      hGbd (integrable_const _) (by
        filter_upwards [hPath] with ω hw
        intro u hu
        exact (((hw u (Ioo_subset_Icc_self hu)).1).hasDerivAt
          (Icc_mem_nhds hu.1 hu.2)).norm_sq)


omit [MeasurableSpace Ω] in
/-- The Young-inequality step from (163) to the squared parameter
error bound. The two residuals are the data expectations of squares,
with their square roots in the velocity estimate. -/
theorem parameterCoupling_normSquareDerivative_le
    (e v : E) {C Rz Rp : ℝ} (hC : 0 ≤ C) (hz : 0 ≤ Rz) (hp : 0 ≤ Rp)
    (hv : ‖v‖ ≤ C * (‖e‖ + Real.sqrt Rz + Real.sqrt Rp)) :
    2 * ⟪e, v⟫_ℝ ≤ C * (4 * ‖e‖ ^ 2 + Rz + Rp) := by
  have hzY : 2 * ‖e‖ * Real.sqrt Rz ≤ ‖e‖ ^ 2 + Rz := by
    nlinarith only [sq_nonneg (‖e‖ - Real.sqrt Rz), Real.sq_sqrt hz]
  have hpY : 2 * ‖e‖ * Real.sqrt Rp ≤ ‖e‖ ^ 2 + Rp := by
    nlinarith only [sq_nonneg (‖e‖ - Real.sqrt Rp), Real.sq_sqrt hp]
  calc
    2 * ⟪e, v⟫_ℝ ≤ 2 * (‖e‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (real_inner_le_norm e v) (by positivity)
    _ ≤ 2 * (‖e‖ * (C * (‖e‖ + Real.sqrt Rz + Real.sqrt Rp))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (norm_nonneg _)) (by positivity)
    _ = C * (2 * ‖e‖ ^ 2 + 2 * ‖e‖ * Real.sqrt Rz + 2 * ‖e‖ * Real.sqrt Rp) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hzY, hpY]) hC

/-- The actual average in (157), which puts the initialization law's
expectation inside the finite layer average. -/
noncomputable def parameterCouplingError
    (ξ : Measure Ω) (L : ℕ) (e : ℝ → Fin L → Ω → E) (t : ℝ) : ℝ :=
  (∑ j : Fin L, ∫ ω, ‖e t j ω‖ ^ 2 ∂ξ) / (L : ℝ)

set_option maxHeartbeats 700000 in
/-- Continuous-time parameter comparison (163)–(166). The two residuals
are the *data* square-error expectations, not expectations of a supremum;
the law ξ here is the independent-initialization law. The exact source
of their dimension-uniform bounds is separate (B.1 and B.3 plus B.1's
deterministic two-trajectory stability). -/
theorem parameterCouplingError_le_inv_depth
    (ξ : Measure Ω) [IsProbabilityMeasure ξ] (L : ℕ) (hL : 0 < L)
    {T C D M V : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (e v : ℝ → Fin L → Ω → E) (Rz Rp : ℝ → Fin L → Ω → ℝ)
    (hE : ∀ t ∈ Icc 0 T, ∀ j, AEStronglyMeasurable (e t j) ξ)
    (hV : ∀ t ∈ Icc 0 T, ∀ j, AEStronglyMeasurable (v t j) ξ)
    (h0 : ∀ᵐ ω ∂ξ, ∀ j, e 0 j ω = 0)
    (hPath : ∀ᵐ ω ∂ξ, ∀ (j : Fin L) t, t ∈ Icc 0 T →
      HasDerivWithinAt (fun u => e u j ω) (v t j ω) (Icc 0 T) t ∧
      ‖e t j ω‖ ≤ M ∧ ‖v t j ω‖ ≤ V)
    (hRI : ∀ t ∈ Ioo 0 T, ∀ j, Integrable (Rz t j) ξ ∧ Integrable (Rp t j) ξ)
    (hVel : ∀ t ∈ Ioo 0 T, ∀ j, ∀ᵐ ω ∂ξ,
      0 ≤ Rz t j ω ∧ 0 ≤ Rp t j ω ∧
      ‖v t j ω‖ ≤ C * (‖e t j ω‖ + Real.sqrt (Rz t j ω) + Real.sqrt (Rp t j ω)))
    (hResid : ∀ t ∈ Ioo 0 T, ∀ j,
      (∫ ω, Rz t j ω ∂ξ) + (∫ ω, Rp t j ω ∂ξ) ≤
        D * (parameterCouplingError ξ L e t + 1 / (L : ℝ)))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    parameterCouplingError ξ L e t ≤
      (Real.exp ((C * (4 + D)) * T) - 1) / (L : ℝ) := by
  classical
  let F (j : Fin L) (t : ℝ) := ∫ ω, ‖e t j ω‖ ^ 2 ∂ξ
  let G (j : Fin L) (t : ℝ) := ∫ ω, 2 * ⟪e t j ω, v t j ω⟫_ℝ ∂ξ
  let A (t : ℝ) := (∑ j : Fin L, F j t) / (L : ℝ)
  let A' (t : ℝ) := (∑ j : Fin L, G j t) / (L : ℝ)
  let ε : ℝ := 1 / (L : ℝ)
  have hLr : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have hε : 0 ≤ ε := div_nonneg zero_le_one hLr.le
  have hF j : ContinuousOn (F j) (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T, Integrable (fun ω => 2 * ⟪e t j ω, v t j ω⟫_ℝ) ξ ∧
      HasDerivAt (F j) (G j t) t :=
    parameterCoupling_squareExpectation_calculus ξ hM (fun t ω => e t j ω) (fun t ω => v t j ω)
      (fun t ht => hE t ht j) (fun t ht => hV t ht j)
      (hPath.mono (fun _ hw t ht => hw j t ht))
  have hAc : ContinuousOn A (Icc 0 T) :=
    (continuousOn_finset_sum Finset.univ (fun j _ => (hF j).1)).div_const _
  have hAD (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt A (A' t) t :=
    (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => ((hF j).2 t ht).2)).div_const _
  have hF₀ (j : Fin L) : F j 0 = 0 := by
    have hz : (fun ω => ‖e 0 j ω‖ ^ 2) =ᵐ[ξ] fun _ => (0 : ℝ) := by
      filter_upwards [h0] with ω hw
      simp [hw j]
    unfold F
    rw [integral_congr_ae hz, integral_zero]
  have hA₀ : A 0 = 0 := by simp [A, hF₀]
  have hFI (j : Fin L) (t : ℝ) (ht : t ∈ Ioo 0 T) : Integrable (fun ω => ‖e t j ω‖ ^ 2) ξ := by
    refine Integrable.of_bound
      ((continuous_norm.pow 2).comp_aestronglyMeasurable (hE t (Ioo_subset_Icc_self ht) j))
      (M ^ 2) ?_
    filter_upwards [hPath] with ω hw
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hw j t (Ioo_subset_Icc_self ht)).2.1 2
  have hG (j : Fin L) (t : ℝ) (ht : t ∈ Ioo 0 T) :
      G j t ≤ (4 * C) * F j t + C * D * (A t + ε) := by
    obtain ⟨hIz, hIp⟩ := hRI t ht j
    have hI4 : Integrable (fun ω => 4 * ‖e t j ω‖ ^ 2) ξ := (hFI j t ht).const_mul 4
    have hIr : Integrable (fun ω => C * (4 * ‖e t j ω‖ ^ 2 + Rz t j ω + Rp t j ω)) ξ :=
      ((hI4.add hIz).add hIp).const_mul C
    have hm := integral_mono_ae (((hF j).2 t ht).1) hIr
      ((hVel t ht j).mono (fun ω hω =>
        parameterCoupling_normSquareDerivative_le (e t j ω) (v t j ω) hC hω.1 hω.2.1 hω.2.2))
    have hIeq :
        (∫ ω, C * (4 * ‖e t j ω‖ ^ 2 + Rz t j ω + Rp t j ω) ∂ξ) =
        C * (4 * F j t + (∫ ω, Rz t j ω ∂ξ) + (∫ ω, Rp t j ω ∂ξ)) := by
      rw [integral_const_mul C (fun ω => 4 * ‖e t j ω‖ ^ 2 + Rz t j ω + Rp t j ω)]
      have hsum₂ := integral_add (hI4.add hIz) hIp
      change (∫ ω, 4 * ‖e t j ω‖ ^ 2 + Rz t j ω + Rp t j ω ∂ξ) =
        (∫ ω, 4 * ‖e t j ω‖ ^ 2 + Rz t j ω ∂ξ) + (∫ ω, Rp t j ω ∂ξ) at hsum₂
      have hsum₁ := integral_add hI4 hIz
      change (∫ ω, 4 * ‖e t j ω‖ ^ 2 + Rz t j ω ∂ξ) =
        (∫ ω, 4 * ‖e t j ω‖ ^ 2 ∂ξ) + (∫ ω, Rz t j ω ∂ξ) at hsum₁
      rw [hsum₂, hsum₁, integral_const_mul]
    rw [hIeq] at hm
    change G j t ≤ C * (4 * F j t + (∫ ω, Rz t j ω ∂ξ) + (∫ ω, Rp t j ω ∂ξ)) at hm
    have hfr : (∫ ω, Rz t j ω ∂ξ) + (∫ ω, Rp t j ω ∂ξ) ≤ D * (A t + ε) :=
      hResid t ht j
    calc
      _ ≤ C * (4 * F j t + (∫ ω, Rz t j ω ∂ξ) + (∫ ω, Rp t j ω ∂ξ)) := hm
      _ = (4 * C) * F j t + C * ((∫ ω, Rz t j ω ∂ξ) + (∫ ω, Rp t j ω ∂ξ)) := by ring
      _ ≤ _ := by
        rw [mul_assoc C D (A t + ε)]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hfr hC)
  have hDa (t : ℝ) (ht : t ∈ Ioo 0 T) : A' t ≤ (C * (4 + D)) * (A t + ε) := by
    have hS : (∑ j : Fin L, G j t) ≤
        (∑ j : Fin L, ((4 * C) * F j t + C * D * (A t + ε))) :=
      Finset.sum_le_sum (fun j _ => hG j t ht)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hS
    have hAv : (∑ j : Fin L, F j t) = A t * (L : ℝ) := by
      dsimp only [A]
      rw [div_mul_cancel₀ _ hLr.ne']
    rw [hAv] at hS
    have hAvgBound : A' t ≤ (4 * C) * A t + C * D * (A t + ε) := by
      apply (div_le_iff₀ hLr).mpr
      calc
        _ ≤ _ := hS
        _ = _ := by ring
    exact hAvgBound.trans (by nlinarith only [mul_nonneg hC hε])
  have hMain := parameterCoupling_scalar_gronwall hT hAc hA₀ hAD hDa t ht
  have hExp : Real.exp ((C * (4 + D)) * t) ≤ Real.exp ((C * (4 + D)) * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hC (by positivity)))
  have hMul := mul_le_mul_of_nonneg_left (sub_le_sub_right hExp 1) hε
  calc
    parameterCouplingError ξ L e t = A t := rfl
    _ ≤ _ := hMain.trans hMul
    _ = _ := by dsimp only [ε]; ring

end CompositionalNetwork
