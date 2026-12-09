import CompositionalNetwork.CLT.WeakContinuousObserverMoment
import CompositionalNetwork.CLT.InitializedSamplingMaximalMoment
import CompositionalNetwork.CLT.SamplingPhysicalRectangle

/-! Direct Bochner covariance of the physical sampling limit. Uniform
moments of the genuine native raw paths justify passing the unbounded
product, independently of Gaussian characteristic differentiation. -/
namespace CompositionalNetwork.CLT
open MeasureTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology

variable {Θ H : Type*}
  [NormedAddCommGroup Θ] [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

set_option maxSynthPendingDepth 3 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1300000 in
/-- The actual covariance (41), as an ordinary integral of two scalar
projections of the same full physical weak limit. No Gaussian moment
formula is needed, including for degenerate limits. -/
theorem physicalSamplingLimit_ordinary_covariance
    {T : ℝ} (hT : 0 ≤ T) (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (hMom : InitialPathMoment μ₀)
    (F : Icc (0:ℝ) T → Depth → Θ → H)
    (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hB : ∀ t s a, ‖F t s a‖ ≤ M)
    (hCenter : ∀ t s k, (∫ a, ⟪F t s a,k⟫_ℝ ∂depthMarginal μ₀ s) = 0)
    (hTime : ∀ t u : Icc (0:ℝ) T, ∀ s : Depth, ∀ a,
      ‖F t s a-F u s a‖ ≤ D*|(t:ℝ)-(u:ℝ)|)
    (hDepth : ∀ t (r s : Depth) a b,
      ‖F t r a-F t s b‖ ≤ D*(|(r:ℝ)-(s:ℝ)|+dist a b))
    [MeasurableSpace C((Icc (0:ℝ) T) × Depth,H)]
    [BorelSpace C((Icc (0:ℝ) T) × Depth,H)]
    (ν : ProbabilityMeasure C((Icc (0:ℝ) T) × Depth,H))
    (hν : Tendsto (fun n => initializedPhysicalSamplingPathProbability hT μ₀ F hF (samplingWidth n))
      atTop (𝓝 ν))
    (t u : Icc (0:ℝ) T) (s r : Depth) (e f : H) :
    Integrable (fun w : C((Icc (0:ℝ) T) × Depth,H) => ⟪w (t,s),e⟫_ℝ*⟪w (u,r),f⟫_ℝ)
      (ν : Measure C((Icc (0:ℝ) T) × Depth,H)) ∧
    (∫ w : C((Icc (0:ℝ) T) × Depth,H), ⟪w (t,s),e⟫_ℝ*⟪w (u,r),f⟫_ℝ
      ∂(ν : Measure C((Icc (0:ℝ) T) × Depth,H))) =
      ∫ x in (0:ℝ)..min (s:ℝ) (r:ℝ), samplingCovarianceDensity μ₀ F t u e f x := by
  let W := C((Icc (0:ℝ) T) × Depth,H)
  let P (n : ℕ) := initializedPhysicalSamplingPathProbability hT μ₀ F hF (samplingWidth n)
  let q (w : W) := ⟪w (t,s),e⟫_ℝ*⟪w (u,r),f⟫_ℝ
  have hq : Continuous q := ((continuous_eval_const (t,s)).inner continuous_const).mul
    ((continuous_eval_const (u,r)).inner continuous_const)
  have hCont (t : Icc (0:ℝ) T) (s : Depth) : Continuous (F t s) := hF.comp
    (continuous_const.prodMk continuous_id : Continuous (fun a : Θ => ((t,s),a)))
  let C : ℝ := 30^8*(4*(hilbertEvenMomentConstant 4*(M^8+(D*T)^8))/
      (1-(4:ℝ)*(2⁻¹)^4/(7/8:ℝ)^8))
  let K : ℝ≥0 := Real.toNNReal ((‖e‖*‖f‖)^2)
  have hK : (K : ℝ) = (‖e‖*‖f‖)^2 := Real.coe_toNNReal _ (sq_nonneg _)
  have hMoment (n : ℕ) :
      (∫⁻ a, ENNReal.ofReal (‖initializedSamplingPath hT (samplingWidth n) F hF a‖^8)
        ∂independentInitializationLaw (samplingWidth n) μ₀) ≤ ENNReal.ofReal C :=
    lintegral_pow_eight_norm_initializedSamplingPath_le hT μ₀ F hF
      hM hD hB hCont hCenter hTime (samplingWidth n)
  have hProduct (n : ℕ) (a : Fin (samplingWidth n) → Θ) :
      ‖q (initializedPhysicalSamplingPath hT (samplingWidth n) F hF a)‖ ≤
      ‖initializedSamplingPath hT (samplingWidth n) F hF a‖^2*(‖e‖*‖f‖) := by
    let w := initializedSamplingPath hT (samplingWidth n) F hF a
    have hw (v : Icc (0:ℝ) T) (l : Depth) :
        (initializedPhysicalSamplingPath hT (samplingWidth n) F hF a) (v,l) =
          w (samplingNormalizedTime hT v,l) := rfl
    simp only [q,hw,norm_mul]
    calc
      _ ≤ (‖w (samplingNormalizedTime hT t,s)‖*‖e‖)*
          (‖w (samplingNormalizedTime hT u,r)‖*‖f‖) :=
        mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _) (norm_nonneg _) (by positivity)
      _ ≤ (‖w‖*‖e‖)*(‖w‖*‖f‖) := by
        gcongr <;> exact ContinuousMap.norm_coe_le_norm _ _
      _ = _ := by change _ = ‖w‖^2*(‖e‖*‖f‖); ring
  let A : ℝ≥0 := K*(1+Real.toNNReal C)
  have hSigned (ε : ℝ) (hε : ‖ε‖ = 1) (n : ℕ) :
      (∫⁻ w, ENNReal.ofReal (ε*q w)^2 ∂(P n : Measure W)) ≤ ↑A := by
    let aLaw := independentInitializationLaw (samplingWidth n) μ₀
    let U := initializedPhysicalSamplingPath hT (samplingWidth n) F hF
    let V := initializedSamplingPath hT (samplingWidth n) F hF
    have hU : Continuous U := continuous_initializedPhysicalSamplingPath hT (samplingWidth n) F hF
    have hVM : Measurable (fun a => ENNReal.ofReal (‖V a‖^8)) :=
      ENNReal.measurable_ofReal.comp
        ((continuous_initializedSamplingPath hT (samplingWidth n) F hF).norm.pow 8).measurable
    have hObs : Measurable (fun w => ENNReal.ofReal (ε*q w)^2) :=
      (ENNReal.measurable_ofReal.comp ((continuous_const (y:=ε)).mul hq).measurable).pow_const 2
    change (∫⁻ w, ENNReal.ofReal (ε*q w)^2 ∂Measure.map U aLaw) ≤ _
    rw [lintegral_map hObs hU.measurable]
    calc
      _ ≤ ∫⁻ a, (K : ℝ≥0∞)*(1+ENNReal.ofReal (‖V a‖^8)) ∂aLaw := by
        apply lintegral_mono
        intro a
        have he : ε*q (U a) ≤ ‖q (U a)‖ := by
          calc
            _ ≤ ‖ε*q (U a)‖ := le_abs_self _
            _ = _ := by rw [norm_mul,hε,one_mul]
        have hp := hProduct n a
        have hx : ‖V a‖^4 ≤ 1+‖V a‖^8 := by
          by_cases hx : ‖V a‖ ≤ 1
          · exact (pow_le_one₀ (norm_nonneg _) hx).trans (le_add_of_nonneg_right (by positivity))
          · exact (pow_le_pow_right₀ (le_of_not_ge hx) (by decide)).trans
              (le_add_of_nonneg_left zero_le_one)
        have ht : (‖V a‖^2*(‖e‖*‖f‖))^2 ≤ (K:ℝ)*(1+‖V a‖^8) := by
          rw [mul_pow,← pow_mul,hK]
          norm_num
          rw [mul_comm (‖V a‖^4)]
          exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
        calc
          _ ≤ (ENNReal.ofReal (‖V a‖^2*(‖e‖*‖f‖)))^2 :=
            pow_le_pow_left' (ENNReal.ofReal_le_ofReal (he.trans hp)) 2
          _ = ENNReal.ofReal ((‖V a‖^2*(‖e‖*‖f‖))^2) :=
            (ENNReal.ofReal_pow (by positivity) 2).symm
          _ ≤ ENNReal.ofReal ((K:ℝ)*(1+‖V a‖^8)) := ENNReal.ofReal_le_ofReal ht
          _ = _ := by rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _),
              ENNReal.ofReal_add zero_le_one (by positivity),ENNReal.ofReal_one,
              ENNReal.ofReal_coe_nnreal]
      _ = (K : ℝ≥0∞)*(1+∫⁻ a, ENNReal.ofReal (‖V a‖^8) ∂aLaw) := by
        rw [lintegral_const_mul _ (measurable_const.add hVM),lintegral_add_left measurable_const,
          lintegral_const,measure_univ,mul_one]
      _ ≤ ↑A := by
        have heq : ENNReal.ofReal C = (Real.toNNReal C : ℝ≥0∞) :=
          rfl
        dsimp only [A]
        rw [ENNReal.coe_mul,ENNReal.coe_add,ENNReal.coe_one,← heq]
        gcongr
        exact hMoment n
  obtain ⟨hInt,hLim⟩ := continuous_integral_tendsto_of_uniform_observer_square P ν hν q hq A
    (fun n => by simpa only [one_mul] using hSigned 1 (by simp) n)
    (fun n => by simpa only [neg_one_mul] using hSigned (-1) (by simp) n)
  have hCov := tendsto_initializedSamplingField_covariance μ₀ hMom F hM hD
    hB hCont hCenter hDepth t u s r e f
  have hId (n : ℕ) : (∫ w, q w ∂(P n : Measure W)) =
      ∫ a, ⟪initializedSamplingField (samplingWidth n) F t s a,e⟫_ℝ *
        ⟪initializedSamplingField (samplingWidth n) F u r a,f⟫_ℝ
        ∂independentInitializationLaw (samplingWidth n) μ₀ := by
    change (∫ w, q w ∂Measure.map (initializedPhysicalSamplingPath hT (samplingWidth n) F hF)
      (independentInitializationLaw (samplingWidth n) μ₀)) = _
    rw [integral_map (continuous_initializedPhysicalSamplingPath hT (samplingWidth n) F hF).measurable.aemeasurable
        hq.aestronglyMeasurable]
    apply integral_congr_ae (Eventually.of_forall fun a => ?_)
    change ⟪initializedPhysicalSamplingPath hT (samplingWidth n) F hF a (t,s),e⟫_ℝ*
      ⟪initializedPhysicalSamplingPath hT (samplingWidth n) F hF a (u,r),f⟫_ℝ = _
    rw [initializedPhysicalSamplingPath_apply hT (samplingWidth n) F hF a t s,
      initializedPhysicalSamplingPath_apply hT (samplingWidth n) F hF a u r]
  exact ⟨hInt,tendsto_nhds_unique hLim (by simpa only [hId] using hCov)⟩

end CompositionalNetwork.CLT
