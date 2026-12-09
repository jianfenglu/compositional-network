module

public import CompositionalNetwork.LLN.ParameterCouplingFiniteTransfer
public import CompositionalNetwork.LLN.PrefixIndependence
public import CompositionalNetwork.FiniteBounds
public import Mathlib.Analysis.Calculus.ContDiff.Comp

@[expose] public section

/-! # Deterministic-to-mean-square transfer for Appendix B.3 -/

namespace CompositionalNetwork
open MeasureTheory
open scoped NNReal BigOperators

variable {Ω Θ d : Type*} [MeasurableSpace Ω] [Fintype d]
variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
variable [MeasurableSpace (EuclideanSpace ℝ d)] [BorelSpace (EuclideanSpace ℝ d)]
variable [MeasurableSpace (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)]
variable [BorelSpace (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
local notation "Z" => EuclideanSpace ℝ d

/-- The literal existing backward recursion is measurable even when its
terminal and all sampled Jacobians depend on the same random label. -/
theorem measurable_backwardState_of_layers (L : ℕ+)
    (J : Fin L → Ω → (Z →L[ℝ] Z)) (hJ : ∀ i, Measurable (J i))
    (terminal : Ω → Z) (hTerminal : Measurable terminal) (j : Fin (L.val + 1)) :
    Measurable (fun ω => backwardState L (fun i => J i ω) (terminal ω) j) := by
  induction j using Fin.reverseInduction with
  | last => simpa only [backwardState_last] using hTerminal
  | cast i hi =>
    let T (ω : Ω) := ContinuousLinearMap.id ℝ Z + (L.val : ℝ)⁻¹ • J i ω
    have hS : Measurable (fun ω => (L.val : ℝ)⁻¹ • J i ω) := by
      simpa only [Pi.smul_apply] using ((hJ i).const_smul ((L.val : ℝ)⁻¹))
    have hT : Measurable T := measurable_const.add hS
    let A : (Z →L[ℝ] Z) → (Z →L[ℝ] Z) := ContinuousLinearMap.adjoint
    have hA : Measurable A := ContinuousLinearMap.adjoint.continuous.measurable
    let ev : (Z →L[ℝ] Z) × Z → Z := fun w => w.1 w.2
    have hev : Measurable ev := (continuous_fst.clm_apply continuous_snd).measurable
    let sample : Ω → (Z →L[ℝ] Z) × Z := fun ω =>
      (A (T ω), backwardState L (fun i => J i ω) (terminal ω) i.succ)
    have hSample : Measurable sample := (hA.comp hT).prodMk hi
    have H : Measurable (ev ∘ sample) := hev.comp hSample
    simpa only [ev, sample, T, A, Function.comp_apply, backwardState_castSucc] using H

omit [MeasurableSpace (EuclideanSpace ℝ d)] [BorelSpace (EuclideanSpace ℝ d)]
  [MeasurableSpace (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)]
  [BorelSpace (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)] in
private theorem integrable_sq_of_bound {f : Ω → Z} (hf : AEStronglyMeasurable f μ)
    {R : ℝ} (hR : ∀ ω, ‖f ω‖ ≤ R) : Integrable (fun ω => ‖f ω‖ ^ 2) μ := by
  apply Integrable.of_bound (hf.norm.pow 2) (R ^ 2)
  filter_upwards [] with ω
  simpa only [Pi.pow_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖f ω‖)] using
    pow_le_pow_left₀ (norm_nonneg _) (hR ω) 2

set_option maxHeartbeats 1000000 in
/-- B.2/B.3 transfer from a deterministic-terminal intermediate
backward recurrence to the true auxiliary adjoint. Both recurrences
use literally the same sampled labels. Independence is not needed at
this later comparison step. -/
theorem auxiliaryAdjoint_transfer_of_intermediate
    (L : ℕ+) {φ : Z → Θ → Z} (K : ℝ≥0) (hReg : ContinuumResidualRegularity φ K)
    (θ : Fin L → Ω → Θ) (hθ : ∀ i, Measurable (θ i))
    (x₀ y : Z) (q p : Fin (L.val + 1) → Z)
    {M₁ M₂ CF CI : ℝ}
    (hM₁ : ∀ j : Fin (L.val + 1), ‖q j‖ ≤ M₁)
    (hM₂ : ∀ j : Fin (L.val + 1), ‖p j‖ ≤ M₂)
    (hF : ∀ j : Fin (L.val + 1),
      (∫ ω, ‖forwardState L φ (fun i => θ i ω) x₀ j - q j‖ ^ 2 ∂μ) ≤ CF / (L.val : ℝ))
    (hI : ∀ j : Fin (L.val + 1),
      (∫ ω, ‖backwardState L (fun i => continuumStatePartial φ (q i.castSucc) (θ i ω))
        (q (Fin.last L) - y) j - p j‖ ^ 2 ∂μ) ≤ CI / (L.val : ℝ))
    (j : Fin (L.val + 1)) :
    let M := max (Real.exp K * ‖x₀‖) M₁ + ‖y‖
    let C := Real.exp K * max 1 ((K : ℝ) * (Real.exp K * M))
    let hDiff : ∀ a, Differentiable ℝ (fun z => φ z a) := fun a =>
      (hReg.smooth.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.comp
        (differentiable_id.prodMk (differentiable_const (c := a)))
    (∫ ω, ‖networkAdjoint L φ hDiff (fun i => θ i ω) x₀ y j - p j‖ ^ 2 ∂μ) ≤
      (12 * C ^ 2 * CF + 2 * CI) / (L.val : ℝ) := by
  let M := max (Real.exp K * ‖x₀‖) M₁ + ‖y‖
  let C := Real.exp K * max 1 ((K : ℝ) * (Real.exp K * M))
  let hDiff : ∀ a, Differentiable ℝ (fun z => φ z a) := fun a =>
    (hReg.smooth.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.comp
      (differentiable_id.prodMk (differentiable_const (c := a)))
  let F (r : Fin (L.val + 1)) (ω : Ω) := forwardState L φ (fun i => θ i ω) x₀ r
  let A (ω : Ω) := networkAdjoint L φ hDiff (fun i => θ i ω) x₀ y j
  let I (ω : Ω) := backwardState L (fun i => continuumStatePartial φ (q i.castSucc) (θ i ω))
    (q (Fin.last L) - y) j
  let e (r : Fin (L.val + 1)) (ω : Ω) := ‖F r ω - q r‖ ^ 2
  let h : ℝ := (L.val : ℝ)⁻¹
  have hL : 0 < (L.val : ℝ) := Nat.cast_pos.mpr L.pos
  have hFin (r : Fin (L.val + 1)) (ω : Ω) : ‖F r ω‖ ≤ Real.exp K * ‖x₀‖ :=
    norm_forwardState_le_exp φ K.coe_nonneg hReg.zero hDiff hReg.state_bound L (fun i => θ i ω) x₀ r
  have hTerm (ω : Ω) : max ‖F (Fin.last L) ω - y‖ ‖q (Fin.last L) - y‖ ≤ M := by
    let N := max (Real.exp (K : ℝ) * ‖x₀‖) M₁
    have hA₁ : ‖F (Fin.last L) ω‖ ≤ N :=
      (hFin (Fin.last L) ω).trans (le_max_left (Real.exp (K : ℝ) * ‖x₀‖) M₁)
    have hA₂ : ‖q (Fin.last L)‖ ≤ N :=
      (hM₁ (Fin.last L)).trans (le_max_right (Real.exp (K : ℝ) * ‖x₀‖) M₁)
    exact max_le ((norm_sub_le (F (Fin.last L) ω) y).trans (add_le_add hA₁ le_rfl))
      ((norm_sub_le (q (Fin.last L)) y).trans (add_le_add hA₂ le_rfl))
  have hFMeas (r : Fin (L.val + 1)) : Measurable (F r) :=
    measurable_forwardState_of_layers L hReg.smooth.continuous.measurable hθ x₀ r
  have hJpart : Continuous (fun a : Z × Θ => continuumStatePartial φ a.1 a.2) := by
    have hC1 : ContDiff ℝ 1 (Function.uncurry (fun (q : Z × Θ) (w : Z) => φ w q.2)) :=
      hReg.smooth.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2) |>.comp
        (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    exact (hC1.fderiv (n := 0) (g := Prod.fst) contDiff_fst (by decide)).continuous
  have hMeasA : Measurable A := by
    apply measurable_backwardState_of_layers
    · intro i
      exact hJpart.measurable.comp ((hFMeas i.castSucc).prodMk (hθ i))
    · exact (hFMeas (Fin.last L)).sub measurable_const
  have hMeasI : Measurable I := by
    apply measurable_backwardState_of_layers
    · intro i
      exact (hReg.statePartial_parameter_lipschitz _).continuous.measurable.comp (hθ i)
    · exact measurable_const
  have hAB (ω : Ω) : ‖A ω‖ ≤ Real.exp K * M := by
    exact (norm_backwardState_le_exp L K.coe_nonneg _ (fun i => hReg.state_bound _ _) _
      j).trans (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (hTerm ω)) (Real.exp_nonneg _))
  have hIB (ω : Ω) : ‖I ω‖ ≤ Real.exp K * M := by
    exact (norm_backwardState_le_exp L K.coe_nonneg _ (fun i => hReg.state_bound _ _) _
      j).trans (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (hTerm ω)) (Real.exp_nonneg _))
  have hFe (r : Fin (L.val + 1)) : Integrable (e r) μ :=
    integrable_sq_of_bound (μ := μ) ((hFMeas r).sub measurable_const).aestronglyMeasurable
      (fun ω => (norm_sub_le _ _).trans (add_le_add (hFin r ω) (hM₁ r)))
  have hDiffInt : Integrable (fun ω => ‖A ω - I ω‖ ^ 2) μ :=
    integrable_sq_of_bound (μ := μ) (hMeasA.sub hMeasI).aestronglyMeasurable
      (fun ω => (norm_sub_le _ _).trans (add_le_add (hAB ω) (hIB ω)))
  have hMInt : Integrable (fun ω => ‖I ω - p j‖ ^ 2) μ :=
    integrable_sq_of_bound (μ := μ) (hMeasI.sub measurable_const).aestronglyMeasurable
      (fun ω => (norm_sub_le _ _).trans (add_le_add (hIB ω) (hM₂ j)))
  have hAInt : Integrable (fun ω => ‖A ω - p j‖ ^ 2) μ :=
    integrable_sq_of_bound (μ := μ) (hMeasA.sub measurable_const).aestronglyMeasurable
      (fun ω => (norm_sub_le _ _).trans (add_le_add (hAB ω) (hM₂ j)))
  have hZZ (z : Z) (a : Θ) : ‖fderiv ℝ (fun w => continuumStatePartial φ w a) z‖ ≤ (K : ℝ) :=
    norm_fderiv_le_of_lipschitz ℝ (hReg.statePartial_state_lipschitz a)
  have hZΘ (z : Z) (a : Θ) : ‖fderiv ℝ (continuumStatePartial φ z) a‖ ≤ (K : ℝ) :=
    norm_fderiv_le_of_lipschitz ℝ (hReg.statePartial_parameter_lipschitz z)
  have hPoint (ω : Ω) : ‖A ω - I ω‖ ^ 2 ≤
      (3 * C ^ 2) * (e (Fin.last L) ω + h * (∑ i : Fin L, e i.castSucc ω)) := by
    have ht := backwardState_sq_sub_le_terminal_state_parameter L hReg hZZ hZΘ
      (fun i => F i.castSucc ω) (fun i => q i.castSucc)
      (fun i => θ i ω) (fun i => θ i ω)
      (F (Fin.last L) ω - y) (q (Fin.last L) - y) (hTerm ω) j
    have hTermEq : (F (Fin.last L) ω - y) - (q (Fin.last L) - y) =
        F (Fin.last L) ω - q (Fin.last L) := by abel
    have hPar : parameterCouplingSampleMeanSquare L (fun i => θ i ω) (fun i => θ i ω) = 0 := by
      simp [parameterCouplingSampleMeanSquare]
    rw [hTermEq, hPar, add_zero] at ht
    exact ht
  have hSumInt : Integrable (fun ω => ∑ i : Fin L, e i.castSucc ω) μ :=
    integrable_finset_sum Finset.univ (fun i _ => hFe i.castSucc)
  have hIntbound : (∫ ω, ‖A ω - I ω‖ ^ 2 ∂μ) ≤
      3 * C ^ 2 * (CF / (L.val : ℝ) + CF / (L.val : ℝ)) := by
    have hAll := integral_mono_ae hDiffInt
      (((hFe (Fin.last L)).add (hSumInt.const_mul h)).const_mul (3 * C ^ 2))
      (Filter.Eventually.of_forall hPoint)
    have hSI : (∫ ω, ∑ i : Fin L, e i.castSucc ω ∂μ) =
        ∑ i : Fin L, ∫ ω, e i.castSucc ω ∂μ := by
      simpa only [Finset.sum_apply] using
        (integral_finset_sum Finset.univ (fun i _ => hFe i.castSucc))
    rw [integral_const_mul] at hAll
    simp only [Pi.add_apply] at hAll
    rw [integral_add (hFe (Fin.last L)) (hSumInt.const_mul h),
      integral_const_mul, hSI] at hAll
    refine hAll.trans (mul_le_mul_of_nonneg_left
      (add_le_add (hF (Fin.last L)) ?_) (by positivity))
    have hs : (∑ i : Fin L, ∫ ω, e i.castSucc ω ∂μ) ≤ ∑ _i : Fin L, CF / (L.val : ℝ) :=
      Finset.sum_le_sum (fun i _ => hF i.castSucc)
    exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hL.le)).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hL.ne', one_mul])
  have hTriangle (ω : Ω) : ‖A ω - p j‖ ^ 2 ≤
      2 * ‖A ω - I ω‖ ^ 2 + 2 * ‖I ω - p j‖ ^ 2 := by
    have ht : ‖A ω - p j‖ ≤ ‖A ω - I ω‖ + ‖I ω - p j‖ := by
      simpa only [← dist_eq_norm] using dist_triangle (A ω) (I ω) (p j)
    refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
    nlinarith [sq_nonneg (‖A ω - I ω‖ - ‖I ω - p j‖)]
  have hBound := integral_mono_ae hAInt
    ((hDiffInt.const_mul 2).add (hMInt.const_mul 2)) (Filter.Eventually.of_forall hTriangle)
  simp only [Pi.add_apply] at hBound
  rw [integral_add (hDiffInt.const_mul 2) (hMInt.const_mul 2),
    integral_const_mul, integral_const_mul] at hBound
  change (∫ ω, ‖A ω - p j‖ ^ 2 ∂μ) ≤ _
  refine hBound.trans ((add_le_add (mul_le_mul_of_nonneg_left hIntbound (by norm_num))
    (mul_le_mul_of_nonneg_left (hI j) (by norm_num))).trans_eq ?_)
  ring

end CompositionalNetwork
