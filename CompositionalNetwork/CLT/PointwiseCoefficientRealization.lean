module

public import CompositionalNetwork.CLT.BoundedLabelReadout

/-! The canonical bounded-label and L² realizations of the same physical M/F,
joined with the already verified response solver. -/

public section
namespace CompositionalNetwork.CLT

open Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {X E Z P : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  [SecondCountableTopology X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

private noncomputable def depthReadoutEval (s : ResponseDepth) :
    ResponseStates Z P →L[ℝ] (Z × P) :=
  ((ContinuousMap.evalCLM ℝ s).comp (ContinuousLinearMap.fst ℝ (DepthResponse Z) (DepthResponse P))).prod
    ((ContinuousMap.evalCLM ℝ s).comp (ContinuousLinearMap.snd ℝ (DepthResponse Z) (DepthResponse P)))

private theorem depthReadoutEval_norm_le (s : ResponseDepth) :
    ‖(depthReadoutEval s : ResponseStates Z P →L[ℝ] (Z × P))‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  rw [one_mul]
  change ‖(w.1 s, w.2 s)‖ ≤ _
  rw [Prod.norm_def]
  apply max_le
  · exact (ContinuousMap.norm_coe_le_norm w.1 s).trans (norm_fst_le w)
  · exact (ContinuousMap.norm_coe_le_norm w.2 s).trans (norm_snd_le w)

set_option maxHeartbeats 1500000 in
/-- The two pointwise matrices of (45),(46) produce exactly the bounded
and Hilbert coefficient fields used by the unrestricted solver. The depth
evaluation used for F is continuous for each state pair, not in the
operator norm as the depth varies. -/
theorem exists_pointwiseRealization
    {T : ℝ} (ν : Measure X) [IsProbabilityMeasure ν] (s : C(X, ResponseDepth))
    (A : ResponsePath T (DepthResponse (Z →L[ℝ] Z)))
    (Aadj : ResponsePath T (DepthResponse (P →L[ℝ] P)))
    (J : Z →L[ℝ] P)
    (B : ResponsePath T (DepthResponse Z →L[ℝ] DepthResponse P))
    (C : ResponsePath T (Lp E 2 ν →L[ℝ] DepthResponse Z))
    (D : ResponsePath T (Lp E 2 ν →L[ℝ] DepthResponse P))
    (m : Icc (0 : ℝ) T → X → E →L[ℝ] E)
    (f : Icc (0 : ℝ) T → X → (Z × P) →L[ℝ] E)
    (hm : ∀ t, Continuous (m t)) (hf : ∀ t, Continuous (f t))
    (Bm Bf Dm Df : ℝ≥0)
    (hBm : ∀ t x, ‖m t x‖ ≤ (Bm : ℝ)) (hBf : ∀ t x, ‖f t x‖ ≤ (Bf : ℝ))
    (hDm : ∀ t u x, ‖m t x - m u x‖ ≤ (Dm : ℝ) * |(t : ℝ) - u|)
    (hDf : ∀ t u x, ‖f t x - f u x‖ ≤ (Df : ℝ) * |(t : ℝ) - u|) :
    ∃ c : CoupledResponseCoefficients T Z P (Lp E 2 ν),
      c.A = A ∧ c.Aadj = Aadj ∧ c.J = J ∧ c.B = B ∧ c.C = C ∧ c.D = D ∧
      ∃ l : PointwiseParameterCoefficients X E c,
        l.toClass = responseParameterToL2 ν ∧
        (∀ x t, l.mt x t = m t x) ∧
        (∀ t (w : ResponseStates Z P) x, l.f t w x = f t x (w.1 (s x), w.2 (s x))) := by
  let eM := BoundedContinuousFunction.evalCLM ℝ (α := X) (β := E)
  have hEnM (x : X) : ‖eM x‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    simp only [one_mul, eM]
    exact u.norm_coe_le_norm x
  let M₁ (t : Icc (0 : ℝ) T) := boundedLabelReadout (m t) (hm t) Bm.coe_nonneg (hBm t)
    eM (fun u => u.continuous) zero_le_one hEnM
  have hMc : Continuous M₁ := by
    apply (show LipschitzWith Dm M₁ from ?_).continuous
    apply LipschitzWith.of_dist_le_mul (f := M₁)
    intro t u
    rw [dist_eq_norm (M₁ t)]
    change _ ≤ (Dm : ℝ) * dist (t : ℝ) (u : ℝ)
    rw [Real.dist_eq]
    have hh := norm_boundedLabelReadout_sub_le (m t) (m u) (hm t) (hm u) Bm.coe_nonneg
      (hBm t) (hBm u) eM (fun v => v.continuous) zero_le_one hEnM
      (mul_nonneg Dm.coe_nonneg (abs_nonneg ((t : ℝ) - u))) (hDm t u)
    simpa only [mul_one] using hh
  let eF (x : X) : ResponseStates Z P →L[ℝ] (Z × P) := depthReadoutEval (s x)
  have heF (w : ResponseStates Z P) : Continuous (fun x => eF x w) :=
    (w.1.continuous.comp s.continuous).prodMk (w.2.continuous.comp s.continuous)
  let hEnF (x : X) : ‖eF x‖ ≤ 1 := depthReadoutEval_norm_le (s x)
  let F₁ (t : Icc (0 : ℝ) T) := boundedLabelReadout (f t) (hf t) Bf.coe_nonneg (hBf t)
    eF heF zero_le_one hEnF
  have hFc : Continuous F₁ := by
    apply (show LipschitzWith Df F₁ from ?_).continuous
    apply LipschitzWith.of_dist_le_mul (f := F₁)
    intro t u
    rw [dist_eq_norm (F₁ t)]
    change _ ≤ (Df : ℝ) * dist (t : ℝ) (u : ℝ)
    rw [Real.dist_eq]
    have hh := norm_boundedLabelReadout_sub_le (f t) (f u) (hf t) (hf u) Bf.coe_nonneg
      (hBf t) (hBf u) eF heF zero_le_one hEnF (mul_nonneg Df.coe_nonneg (abs_nonneg ((t : ℝ) - u)))
      (hDf t u)
    simpa only [mul_one] using hh
  let hB (t : Icc (0 : ℝ) T) : ∀ᵐ x ∂ν, ‖m t x‖ ≤ (Bm : ℝ) := Eventually.of_forall (hBm t)
  let hmeas (t : Icc (0 : ℝ) T) : AEStronglyMeasurable (m t) ν := (hm t).aestronglyMeasurable
  let M₂ (t : Icc (0 : ℝ) T) := l2Kernel (m t) (hmeas t) Bm.coe_nonneg (hB t)
  have hM₂c : Continuous M₂ := by
    apply (show LipschitzWith Dm M₂ from ?_).continuous
    apply LipschitzWith.of_dist_le_mul (f := M₂)
    intro t u
    rw [dist_eq_norm (M₂ t)]
    change _ ≤ (Dm : ℝ) * dist (t : ℝ) (u : ℝ)
    rw [Real.dist_eq]
    exact norm_l2Kernel_sub_le (m t) (m u) (hmeas t) (hmeas u) Bm.coe_nonneg Bm.coe_nonneg
      (mul_nonneg Dm.coe_nonneg (abs_nonneg _)) (hB t) (hB u) (Eventually.of_forall (hDm t u))
  let F₂ (t : Icc (0 : ℝ) T) := (responseParameterToL2 ν).comp (F₁ t)
  have hF₂c : Continuous F₂ := continuous_const.clm_comp hFc
  let c : CoupledResponseCoefficients T Z P (Lp E 2 ν) :=
    ⟨A, Aadj, J, B, C, D, ⟨M₂, hM₂c⟩, ⟨F₂, hF₂c⟩⟩
  have hm_t (x : X) : Continuous (fun t : Icc (0 : ℝ) T => m t x) := by
    apply (show LipschitzWith Dm (fun t : Icc (0 : ℝ) T => m t x) from ?_).continuous
    apply LipschitzWith.of_dist_le_mul (f := fun t : Icc (0 : ℝ) T => m t x)
    intro t u
    rw [dist_eq_norm (m t x)]
    change _ ≤ (Dm : ℝ) * dist (t : ℝ) (u : ℝ)
    rw [Real.dist_eq]
    exact hDm t u x
  let l : PointwiseParameterCoefficients X E c :=
    { toClass := responseParameterToL2 ν
      m := ⟨M₁, hMc⟩
      f := ⟨F₁, hFc⟩
      mt := fun x => ⟨fun t => m t x, hm_t x⟩
      m_apply := fun t u x => by
        change M₁ t u x = m t x (u x)
        exact boundedLabelReadout_apply _ _ _ _ _ _ _ _ _ _
      m_compat := fun t u => by
        change responseParameterToL2 ν (M₁ t u) = M₂ t (responseParameterToL2 ν u)
        exact boundedLabelReadout_toL2 ν (m t) (hm t) Bm.coe_nonneg (hBm t) u
      f_compat := fun t w => by rfl }
  refine ⟨c, rfl, rfl, rfl, rfl, rfl, rfl, l, rfl, fun _ _ => rfl, ?_⟩
  intro t w x
  change F₁ t w x = f t x (w.1 (s x), w.2 (s x))
  rw [show F₁ t w x = f t x (eF x w) from boundedLabelReadout_apply _ _ _ _ _ _ _ _ _ _]
  rfl

end CompositionalNetwork.CLT
