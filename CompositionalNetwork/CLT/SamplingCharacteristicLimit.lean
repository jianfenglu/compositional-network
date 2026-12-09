import CompositionalNetwork.CLT.FiniteReadoutCharacteristic
import CompositionalNetwork.CLT.SamplingScalarCovarianceLimit

/-! The characteristic function of every finite native readout converges
to the scalar centered Gaussian with the integrated covariance (41). -/
namespace CompositionalNetwork
open MeasureTheory Filter Finset Set
open scoped InnerProductSpace

variable {𝒯 Θ H ι : Type*} [Fintype ι]
variable [NormedAddCommGroup Θ] [MeasurableSpace Θ] [BorelSpace Θ]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- The literal finite Cramér–Wold variance supplied by the sum of
independent layers. -/
noncomputable def samplingReadoutVariance (L : ℕ+) (μ₀ : Measure (ParameterPath Θ))
    (F : 𝒯 → Depth → Θ → H) (time : ι → 𝒯) (depth : ι → Depth) (test : ι → H) : ℝ :=
  (L.val:ℝ)⁻¹ * ∑ i : Fin L, ∫ a, (oneLayerSamplingReadout L F time
    (fun j => depth j) test i a)^2 ∂depthMarginal μ₀ (layerDepth L i)

/-- The Cramér–Wold variance computed using only the continuum covariance. -/
noncomputable def limitSamplingReadoutVariance (μ₀ : Measure (ParameterPath Θ))
    (F : 𝒯 → Depth → Θ → H) (time : ι → 𝒯) (depth : ι → Depth) (test : ι → H) : ℝ :=
  ∑ j, ∑ k, ∫ x in (0:ℝ)..min (depth j:ℝ) (depth k:ℝ),
    samplingCovarianceDensity μ₀ F (time j) (time k) (test j) (test k) x

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem samplingReadoutVariance_eq_sum_covariance
    (L : ℕ+) (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (F : 𝒯 → Depth → Θ → H) {M : ℝ}
    (hB : ∀ t s a, ‖F t s a‖ ≤ M) (hC : ∀ t s, Continuous (F t s))
    (hCenter : ∀ t s k, (∫ a, ⟪F t s a,k⟫_ℝ ∂depthMarginal μ₀ s) = 0)
    (time : ι → 𝒯) (depth : ι → Depth) (test : ι → H) :
    samplingReadoutVariance L μ₀ F time depth test =
      ∑ j, ∑ k, ∫ a, ⟪initializedSamplingField L F (time j) (depth j) a,test j⟫_ℝ *
        ⟪initializedSamplingField L F (time k) (depth k) a,test k⟫_ℝ
        ∂independentInitializationLaw L μ₀ := by
  let u (i : Fin L) (j : ι) := forcingWeight L i (depth j)
  let f (i : Fin L) (j : ι) (a : Θ) := ⟪F (time j) (layerDepth L i) a,test j⟫_ℝ
  let g (i : Fin L) (j k : ι) (a : Θ) := (u i j*u i k)*(f i j a*f i k a)
  have hI (i : Fin L) (j k : ι) :
      Integrable (g i j k) (depthMarginal μ₀ (layerDepth L i)) := by
    have hb (j : ι) (a : Θ) : ‖f i j a‖ ≤ M*‖test j‖ :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hB _ _ _) (norm_nonneg _))
    have hM (j : ι) : Continuous (f i j) := (hC _ _).inner continuous_const
    apply Integrable.const_mul _ (u i j*u i k)
    apply Integrable.of_bound ((hM j).mul (hM k)).aestronglyMeasurable
      ((M*‖test j‖)*(M*‖test k‖))
    exact Eventually.of_forall fun a => by
      change ‖f i j a*f i k a‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (hb j a) (hb k a) (norm_nonneg _) ((norm_nonneg _).trans (hb j a))
  have he (i : Fin L) (a : Θ) :
      (oneLayerSamplingReadout L F time (fun j => depth j) test i a)^2 =
        ∑ j, ∑ k, g i j k a := by
    simp only [oneLayerSamplingReadout, pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    dsimp [g,u,f]
    ring
  have hi (i : Fin L) :
      (∫ a, (oneLayerSamplingReadout L F time (fun j => depth j) test i a)^2
        ∂depthMarginal μ₀ (layerDepth L i)) =
      ∑ j, ∑ k, (u i j*u i k)*(∫ a, f i j a*f i k a ∂depthMarginal μ₀ (layerDepth L i)) := by
    simp_rw [he]
    rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ (fun k _ => hI i j k))]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_finset_sum _ (fun k _ => hI i j k)]
    apply Finset.sum_congr rfl
    intro k _
    exact integral_const_mul _ _
  have hCov (j k : ι) := initializedSamplingField_covariance L μ₀ F hB hC hCenter
    (time j) (time k) (depth j) (depth k) (test j) (test k)
  simp_rw [samplingReadoutVariance, hi, hCov, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_comm

theorem tendsto_samplingReadoutVariance
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (hMom : InitialPathMoment μ₀)
    (F : 𝒯 → Depth → Θ → H) {M C : ℝ} (hM : 0 ≤ M) (hC₀ : 0 ≤ C)
    (hB : ∀ t s a, ‖F t s a‖ ≤ M) (hC : ∀ t s, Continuous (F t s))
    (hCenter : ∀ t s k, (∫ a, ⟪F t s a,k⟫_ℝ ∂depthMarginal μ₀ s) = 0)
    (hLip : ∀ t (r s : Depth) a b,
      ‖F t r a-F t s b‖ ≤ C*(|(r:ℝ)-(s:ℝ)|+dist a b))
    (time : ι → 𝒯) (depth : ι → Depth) (test : ι → H) :
    Tendsto (fun n => samplingReadoutVariance (samplingWidth n) μ₀ F time depth test) atTop
      (nhds (limitSamplingReadoutVariance μ₀ F time depth test)) := by
  simp_rw [samplingReadoutVariance_eq_sum_covariance _ μ₀ F hB hC hCenter,
    limitSamplingReadoutVariance]
  exact tendsto_finset_sum _ fun j _ => tendsto_finset_sum _ fun k _ =>
    tendsto_initializedSamplingField_covariance μ₀ hMom F hM hC₀ hB hC hCenter hLip
      (time j) (time k) (depth j) (depth k) (test j) (test k)

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
/-- The finite variance triangle is asymptotically Gaussian whenever its
explicit variance converges. This isolates the scalar remainder before
the full path-law identification. -/
theorem tendsto_samplingCharacteristic_of_variance
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (F : 𝒯 → Depth → Θ → H) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ t s a, ‖F t s a‖ ≤ M) (hC : ∀ t s, Continuous (F t s))
    (hCenter : ∀ t s k, (∫ a, ⟪F t s a,k⟫_ℝ ∂depthMarginal μ₀ s) = 0)
    (time : ι → 𝒯) (depth : ι → Depth) (test : ι → H) (u V : ℝ)
    (hV : Tendsto (fun n => samplingReadoutVariance (samplingWidth n) μ₀ F time depth test)
      atTop (nhds V)) :
    Tendsto (fun n => scalarCharacteristic (independentInitializationLaw (samplingWidth n) μ₀)
      (fun a => ∑ j, ⟪initializedSamplingField (samplingWidth n) F (time j) (depth j) a,test j⟫_ℝ) u)
      atTop (nhds (Complex.exp ((-(u^2*V/2):ℝ):ℂ))) := by
  let B := M*∑ j, ‖test j‖
  let p (n : ℕ) := ((samplingWidth n).val:ℝ)
  let z (n : ℕ) := (Real.sqrt (p n))⁻¹
  let c (n : ℕ) := u / Real.sqrt (p n)
  let A (n : ℕ) := scalarCharacteristic (independentInitializationLaw (samplingWidth n) μ₀)
    (fun a => ∑ j, ⟪initializedSamplingField (samplingWidth n) F (time j) (depth j) a,test j⟫_ℝ) u
  let G (n : ℕ) := Complex.exp ((-(u^2*samplingReadoutVariance (samplingWidth n) μ₀ F time depth test/2):ℝ):ℂ)
  have hp (n : ℕ) : 0 < p n := Nat.cast_pos.mpr (samplingWidth n).pos
  have hz₀ (n : ℕ) : 0 ≤ z n := by dsimp [z]; positivity
  have hz (n : ℕ) : z n^2 = (p n)⁻¹ := by
    simp only [z, inv_pow, Real.sq_sqrt (hp n).le]
  have hc (n : ℕ) : c n = u*z n := div_eq_mul_inv _ _
  have hcut : ∀ᶠ n in atTop, |c n| *B ≤ 1 := by
    have hlim : Tendsto (fun n => |c n| *B) atTop (nhds 0) := by
      simpa only [← hc, mul_zero, abs_zero, zero_mul] using
        ((tendsto_inv_sqrt_samplingWidth.const_mul u).abs.mul_const B)
    exact hlim.eventually_le_const zero_lt_one
  have hG : Tendsto G atTop (nhds (Complex.exp ((-(u^2*V/2):ℝ):ℂ))) := by
    exact (Complex.continuous_exp.tendsto _).comp
      ((Complex.continuous_ofReal.tendsto _).comp ((hV.const_mul (u^2)).div_const 2).neg)
  have hNorm : Tendsto (fun n => ‖A n-G n‖) atTop (nhds 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
      (g := fun n => Real.exp 1*(|u| *B)^3*z n + (u^2*B^2/2)^2*z n^2)
    · filter_upwards [hcut] with n hn
      have hh := initializedSamplingField_characteristic_comparison (samplingWidth n) μ₀ F
        hM hB hC hCenter time (fun j => depth j) test u hn
      dsimp only at hh
      have hGA : c n^2*(∑ i : Fin (samplingWidth n), ∫ a, (oneLayerSamplingReadout
          (samplingWidth n) F time (fun j => depth j) test i a)^2 ∂depthMarginal μ₀
            (layerDepth (samplingWidth n) i)) =
          u^2*samplingReadoutVariance (samplingWidth n) μ₀ F time depth test := by
        rw [hc, mul_pow, hz, samplingReadoutVariance]
        ring
      change ‖A n-Complex.exp ((-(c n^2*_ / 2):ℝ):ℂ)‖ ≤
        p n*(Real.exp 1*(|c n| *B)^3 + (c n^2*B^2/2)^2) at hh
      rw [hGA] at hh
      apply hh.trans_eq
      have hunit : p n*z n^2 = 1 := by rw [hz,mul_inv_cancel₀ (hp n).ne']
      rw [hc, abs_mul, abs_of_nonneg (hz₀ n)]
      calc
        _ = (p n*z n^2) * (Real.exp 1*(|u| *B)^3*z n +
            (u^2*B^2/2)^2*z n^2) := by ring
        _ = _ := by simp only [hunit, one_mul]
    · simpa only [mul_zero, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero] using
        ((tendsto_inv_sqrt_samplingWidth.const_mul (Real.exp 1*(|u| *B)^3)).add
          ((tendsto_inv_sqrt_samplingWidth.pow 2).const_mul ((u^2*B^2/2)^2)))
  have hZero : Tendsto (fun n => A n-G n) atTop (nhds 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    simpa only [sub_zero] using hNorm
  simpa only [sub_add_cancel,zero_add] using hZero.add hG

end CompositionalNetwork
