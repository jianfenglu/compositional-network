import CompositionalNetwork.CLT.PredictionGaussianDifference
import CompositionalNetwork.CLT.SamplingCharacteristicLimit
import CompositionalNetwork.CLT.SamplingPathObservers

/-! The weak limit of a uniformly bounded centered native triangular
array is Gaussian under every continuous linear probe. -/
namespace CompositionalNetwork.CLT
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

variable {Θ E : Type*}
  [NormedAddCommGroup Θ] [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

private noncomputable def dualCharacteristicTest (l : StrongDual ℝ E) :
    BoundedContinuousFunction E ℂ := by
  let g (w : E) : ℂ := Complex.exp ((l w : ℂ) * Complex.I)
  have hg : Continuous g :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp l.continuous).mul continuous_const)
  have hnorm (w : E) : ‖g w‖ = 1 := by simp [g,Complex.norm_exp,Complex.mul_re]
  exact BoundedContinuousFunction.mkOfBound ⟨g,hg⟩ 2
    (fun f u => by
      change dist (g f) (g u) ≤ 2
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans_eq (by rw [hnorm,hnorm]; norm_num))

omit [MeasurableSpace E] [BorelSpace E] in
private theorem dualCharacteristicTest_apply (l : StrongDual ℝ E) (w : E) :
    dualCharacteristicTest l w = Complex.exp ((l w : ℂ) * Complex.I) := rfl

/-- Only one bounded scalar-variance sequence is needed per dual probe.
Each variance subsequence works at every frequency, and the limiting
characteristic identifies the scalar-dilation rule. -/
theorem centeredGaussianDual_of_nativeIndependentColumns
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (column : (L : ℕ+) → Fin L → Θ → E)
    (hcol : ∀ L i, Continuous (column L i)) (M : ℝ) (hM : 0 ≤ M)
    (hBound : ∀ L i a, ‖column L i a‖ ≤ M)
    (hCenter : ∀ L i (l : StrongDual ℝ E),
      (∫ a, l (column L i a) ∂depthMarginal μ₀ (layerDepth L i)) = 0)
    (Q : ℕ → ProbabilityMeasure E) (ν : ProbabilityMeasure E)
    (hQ : Tendsto Q atTop (𝓝 ν))
    (hLaw : ∀ n, let L := samplingWidth n
      (Q n : Measure E) = Measure.map
        (fun a : Fin L → Θ => (Real.sqrt (L.val : ℝ))⁻¹ • ∑ i, column L i (a i))
        (independentInitializationLaw L μ₀)) :
    CenteredGaussianDualCharacteristic (ν : Measure E) := by
  have hExists (l : StrongDual ℝ E) :
      ∃ v : ℝ, 0 ≤ v ∧ ∀ u : ℝ, charFunDual (ν : Measure E) (u • l) =
        Complex.exp ((-(u^2*v/2):ℝ):ℂ) := by
    let B := ‖l‖*M
    let f (L : ℕ+) (i : Fin L) (a : Θ) := l (column L i a)
    let m (L : ℕ+) := independentInitializationLaw L μ₀
    let X (L : ℕ+) (a : Fin L → Θ) : E := (Real.sqrt (L.val:ℝ))⁻¹ • ∑ i, column L i (a i)
    let v (n : ℕ) := let L := samplingWidth n
      (L.val:ℝ)⁻¹ * ∑ i : Fin L, ∫ a, (f L i (a i))^2 ∂m L
    have hB : 0 ≤ B := mul_nonneg (norm_nonneg _) hM
    have hf (L : ℕ+) (i : Fin L) : Measurable (f L i) :=
      (l.continuous.comp (hcol L i)).measurable
    have hfb (L : ℕ+) (i : Fin L) (a : Θ) : |f L i a| ≤ B := by
      rw [← Real.norm_eq_abs]
      exact (l.le_opNorm (column L i a)).trans (mul_le_mul_of_nonneg_left (hBound L i a) (norm_nonneg _))
    have hf₀ (L : ℕ+) (i : Fin L) : (∫ a, f L i (a i) ∂m L) = 0 := by
      rw [← integral_map (measurable_pi_apply i).aemeasurable (hf L i).aestronglyMeasurable,
        independentInitializationLaw_map_eval L μ₀ i]
      exact hCenter L i l
    have hX (L : ℕ+) : Continuous (X L) :=
      continuous_const.smul (continuous_finset_sum _ fun i _ => (hcol L i).comp (continuous_apply i))
    have hb (L : ℕ+) (i : Fin L) : (∫ a, (f L i (a i))^2 ∂m L) ≤ B^2 := by
      letI : IsProbabilityMeasure (m L) := inferInstanceAs (IsProbabilityMeasure (independentInitializationLaw L μ₀))
      apply (le_abs_self _).trans
      rw [← Real.norm_eq_abs]
      have hconst (C : ℝ) : C * (m L).real univ = C := by simp
      rw [← hconst (B^2)]
      apply norm_integral_le_of_norm_le_const
      filter_upwards with a
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hfb L i (a i)) 2
    have hV (n : ℕ) : v n ∈ Icc (0:ℝ) (B^2) := by
      let L := samplingWidth n
      have hp : 0 < (L.val:ℝ) := Nat.cast_pos.2 L.property
      change 0 ≤ (L.val:ℝ)⁻¹ * (∑ i, ∫ a, (f L i (a i))^2 ∂m L) ∧
        (L.val:ℝ)⁻¹ * (∑ i, ∫ a, (f L i (a i))^2 ∂m L) ≤ B^2
      constructor
      · exact mul_nonneg (inv_nonneg.mpr hp.le)
          (Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _)
      · calc
          _ ≤ (L.val:ℝ)⁻¹ * ∑ _ : Fin L, B^2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hb L i) (inv_nonneg.mpr hp.le)
          _ = B^2 := by simp [Finset.sum_const,nsmul_eq_mul]
    obtain ⟨w,hw,σ,hσ,hσV⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) (B^2))).isSeqCompact hV
    refine ⟨w,hw.1,?_⟩
    intro u
    let c (n : ℕ) := u / Real.sqrt ((samplingWidth n).val:ℝ)
    let r (n : ℕ) := (Real.sqrt ((samplingWidth n).val:ℝ))⁻¹
    let A (n : ℕ) := charFunDual (Q n : Measure E) (u • l)
    let G (n : ℕ) := Complex.exp ((-(u^2*v n/2):ℝ):ℂ)
    have hc (n : ℕ) : c n = u*r n := div_eq_mul_inv _ _
    have hr₀ (n : ℕ) : 0 ≤ r n := by dsimp [r]; positivity
    have hr₂ (n : ℕ) : r n ^ 2 = ((samplingWidth n).val:ℝ)⁻¹ := by
      simp [r,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    have hcut : ∀ᶠ n in atTop, |c n| * B ≤ 1 := by
      have hlim : Tendsto (fun n => |c n| * B) atTop (𝓝 0) := by
        simpa only [← hc,mul_zero,abs_zero,zero_mul] using
          ((tendsto_inv_sqrt_samplingWidth.const_mul u).abs.mul_const B)
      exact hlim.eventually_le_const zero_lt_one
    have hA (n : ℕ) : A n =
        scalarCharacteristic (m (samplingWidth n))
          (fun a => ∑ i, f (samplingWidth n) i (a i)) (c n) := by
      dsimp only [A]
      rw [hLaw n, charFunDual_apply,
        integral_map (hX (samplingWidth n)).measurable.aemeasurable]
      · unfold scalarCharacteristic
        apply integral_congr_ae
        filter_upwards with a
        dsimp only [X,c,f]
        rw [ContinuousLinearMap.smul_apply, smul_eq_mul, map_smul, smul_eq_mul, map_sum]
        push_cast
        ring_nf
      · exact (dualCharacteristicTest (u • l)).continuous.aestronglyMeasurable
    have hErr : Tendsto (fun n => ‖A n-G n‖) atTop (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
        (g := fun n => Real.exp 1*(|u| * B)^3*r n + (u^2*B^2/2)^2*r n^2)
      · filter_upwards [hcut] with n hn
        let L := samplingWidth n
        have hcompare := norm_scalarCharacteristic_normalized_row_sub_gaussian_le
          L (fun i (a : Fin L → Θ) => a i) measurable_pi_apply
          (independentInitializationLaw_iIndepFun L μ₀) (f L) (hf L) (hf₀ L) u B hB
          (fun i => Eventually.of_forall fun a => hfb L i (a i)) hn
        dsimp only at hcompare
        have hE : c n^2 * (∑ i : Fin L, ∫ a, (f L i (a i))^2 ∂m L) = u^2*v n := by
          rw [hc,mul_pow,hr₂]
          dsimp only [v,L]
          ring
        change ‖scalarCharacteristic (m L) (fun a => ∑ i, f L i (a i)) (c n) -
          Complex.exp ((-(c n^2 * (∑ i : Fin L, ∫ a, (f L i (a i))^2 ∂m L) / 2):ℝ):ℂ)‖ ≤
          (L.val:ℝ) * (Real.exp 1*(|c n| * B)^3 + ((c n)^2*B^2/2)^2) at hcompare
        rw [← hA n,hE] at hcompare
        apply hcompare.trans_eq
        have hone : (L.val:ℝ)*r n^2 = 1 := by
          rw [hr₂]
          exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt L.property))
        rw [hc,abs_mul,abs_of_nonneg (hr₀ n)]
        calc
          _ = ((L.val:ℝ)*r n^2) *
              (Real.exp 1*(|u| * B)^3*r n + (u^2*B^2/2)^2*r n^2) := by ring
          _ = _ := by rw [hone,one_mul]
      · simpa only [mul_zero, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero] using
          ((tendsto_inv_sqrt_samplingWidth.const_mul (Real.exp 1*(|u| * B)^3)).add
            ((tendsto_inv_sqrt_samplingWidth.pow 2).const_mul ((u^2*B^2/2)^2)))
    have hG : Tendsto (G ∘ σ) atTop (𝓝 (Complex.exp ((-(u^2*w/2):ℝ):ℂ))) :=
      (Complex.continuous_exp.tendsto _).comp
        ((Complex.continuous_ofReal.tendsto _).comp ((hσV.const_mul (u^2)).div_const 2).neg)
    have hZero : Tendsto (fun n => A n-G n) atTop (𝓝 0) := by
      apply tendsto_iff_norm_sub_tendsto_zero.2
      simpa only [sub_zero] using hErr
    have hsub : Tendsto (A ∘ σ) atTop (𝓝 (Complex.exp ((-(u^2*w/2):ℝ):ℂ))) := by
      simpa only [Function.comp_apply,sub_add_cancel,zero_add] using
        (hZero.comp hσ.tendsto_atTop).add hG
    have hWeak : Tendsto A atTop (𝓝 (charFunDual (ν : Measure E) (u • l))) := by
      simpa only [A,dualCharacteristicTest_apply,charFunDual_apply] using
        ((ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hQ)
          (dualCharacteristicTest (u • l))
    exact tendsto_nhds_unique (hWeak.comp hσ.tendsto_atTop) hsub
  choose v hv0 hChar using hExists
  refine ⟨v,hv0,?_,?_⟩
  · intro l c
    have hh := (hChar (c • l) 1).symm.trans (by simpa only [one_smul] using hChar l c)
    have he := congrArg norm hh
    simp only [Complex.norm_exp_ofReal,one_pow,one_mul] at he
    have h := Real.exp_injective he
    linarith
  · intro l
    simpa only [one_smul,one_pow,one_mul,neg_div] using hChar l 1

end CompositionalNetwork.CLT
