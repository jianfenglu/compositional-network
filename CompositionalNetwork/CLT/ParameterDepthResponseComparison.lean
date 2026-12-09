import CompositionalNetwork.CLT.TriangularGronwall

/-! Quantitative dependence of the actual zero-initialized pointwise
parameter response. The input is the pair of integral equations, not an
assumption of label differentiability. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory
open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem pointwiseParameterResponse_differenceBound {T A B D R : ℝ}
    (hT : 0 ≤ T) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (M₁ M₂ : ℝ → E →L[ℝ] E) (q₁ q₂ f₁ f₂ : ℝ → E)
    (hM₁ : Continuous M₁) (hM₂ : Continuous M₂)
    (hq₁ : Continuous q₁) (hq₂ : Continuous q₂)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hM : ∀ t ∈ Icc 0 T, ‖M₁ t‖ ≤ A)
    (hMd : ∀ t ∈ Icc 0 T, ‖M₁ t - M₂ t‖ ≤ B)
    (hQ : ∀ t ∈ Icc 0 T, ‖q₂ t‖ ≤ R)
    (hf : ∀ t ∈ Icc 0 T, ‖f₁ t - f₂ t‖ ≤ D)
    (he₁ : ∀ t ∈ Icc 0 T, q₁ t = ∫ r in 0..t, M₁ r (q₁ r) + f₁ r)
    (he₂ : ∀ t ∈ Icc 0 T, q₂ t = ∫ r in 0..t, M₂ r (q₂ r) + f₂ r) :
    ∀ t ∈ Icc 0 T, ‖q₁ t - q₂ t‖ ≤ (B*R+D) * (Real.exp ((A+1)*T)-1) := by
  let d : ℝ → ℝ := fun r => ‖q₁ r - q₂ r‖
  let V₁ : ℝ → E := fun r => M₁ r (q₁ r) + f₁ r
  let V₂ : ℝ → E := fun r => M₂ r (q₂ r) + f₂ r
  have hd : Continuous d := (hq₁.sub hq₂).norm
  have hv₁ : Continuous V₁ := (hM₁.clm_apply hq₁).add hf₁
  have hv₂ : Continuous V₂ := (hM₂.clm_apply hq₂).add hf₂
  have hnonneg : 0 ≤ B*R+D := add_nonneg (mul_nonneg hB hR) hD
  have hgr : ∀ t ∈ Icc (0 : ℝ) T, d t ≤ (A+1) * ∫ r in 0..t, d r + (B*R+D) := by
    intro t ht
    have he : q₁ t - q₂ t = ∫ r in 0..t, V₁ r - V₂ r := by
      rw [he₁ t ht, he₂ t ht,
        intervalIntegral.integral_sub (hv₁.intervalIntegrable (μ := volume) 0 t)
          (hv₂.intervalIntegrable 0 t)]
    change ‖q₁ t-q₂ t‖ ≤ _
    rw [he, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.norm_integral_le_of_norm_le ht.1 _ 
      ((continuous_const.mul (hd.add continuous_const)).intervalIntegrable 0 t)
    refine ae_of_all _ fun r hr => ?_
    have hr' : r ∈ Icc (0 : ℝ) T := ⟨hr.1.le, hr.2.trans ht.2⟩
    have e : V₁ r - V₂ r =
        M₁ r (q₁ r - q₂ r) + (M₁ r - M₂ r) (q₂ r) + (f₁ r-f₂ r) := by
      simp only [V₁, V₂, map_sub, ContinuousLinearMap.sub_apply]
      abel
    rw [e]
    have h₁ : ‖M₁ r (q₁ r - q₂ r)‖ ≤ A*d r :=
      ((M₁ r).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM r hr') (norm_nonneg _))
    have h₂ : ‖(M₁ r-M₂ r) (q₂ r)‖ ≤ B*R :=
      ((M₁ r-M₂ r).le_opNorm _).trans (mul_le_mul (hMd r hr') (hQ r hr') (norm_nonneg _) hB)
    have h₃ := hf r hr'
    calc
      _ ≤ (‖M₁ r (q₁ r-q₂ r)‖ + ‖(M₁ r-M₂ r) (q₂ r)‖) + ‖f₁ r-f₂ r‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by
        change _ ≤ (A+1)*(d r+(B*R+D))
        nlinarith [show 0 ≤ d r from norm_nonneg _, mul_nonneg hA hnonneg]
  intro t ht
  refine (nonnegativeVolterra_gronwall hd hT (by positivity : 0 ≤ A+1) hgr t ht).trans ?_
  gcongr
  exact ht.2

end CompositionalNetwork.CLT
