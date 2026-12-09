import CompositionalNetwork.CLT.ActualSamplingPathTightness
import CompositionalNetwork.CLT.WeightedSamplingEvenMoment

/-! Centered actual joint raw forcing for the same preassigned, physical
characteristic as the response coefficients, rather than a fresh copy. -/
namespace CompositionalNetwork
open MeasureTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace

private theorem norm_toLp_le_of_bound
    {D E : Type*} [MeasurableSpace D] [NormedAddCommGroup E]
    (ρ : Measure D) [IsProbabilityMeasure ρ]
    {f : D → E} (hf : MemLp f 2 ρ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ᵐ x ∂ρ, ‖f x‖ ≤ B) : ‖hf.toLp f‖ ≤ B := by
  have H : ∀ᵐ x ∂ρ, ‖hf.toLp f x‖ ≤ B := by
    filter_upwards [hf.coeFn_toLp, h] with x hx hb
    simpa only [hx] using hb
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hB H


variable {X Z Θ : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable [MeasurableSpace (Z →L[ℝ] Z)] [BorelSpace (Z →L[ℝ] Z)]
  [SecondCountableTopology (Z →L[ℝ] Z)]

set_option maxHeartbeats 1800000 in
/-- The true two-component Hilbert profile, on a supplied actual flow.
This is the source of a native one-label column of (228). -/
theorem exists_centeredJointSamplingProfile_of_actualCharacteristic
    {T : ℝ} (hT : 0 ≤ T) {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ]
    (hρ : IsCompact ρ.support) {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (G : ℝ → Depth → Θ → Θ)
    (hG0 : ∀ s a, G 0 s a = a)
    (hGD : ∀ s a t, t ∈ Icc (0:ℝ) T → HasDerivWithinAt (fun u => G u s a)
      (continuumCoordinateVelocity ρ φ (z t) (p t) s (G t s a)) (Icc 0 T) t)
    (hMom : InitialPathMoment μ₀) :
    ∃ (F : Icc (0:ℝ) T → Depth → Θ → SamplingProfileSpace ρ) (M : ℝ),
      0 ≤ M ∧
      (∀ (t : Icc (0:ℝ) T) s a, ∃
        (hZ : MemLp (forwardSamplingProfile φ (μ t) (z t) (G t) s a) 2 (ρ.map Prod.fst))
        (hP : MemLp (adjointSamplingProfile φ (μ t) (z t) (p t) (G t) s a) 2 ρ),
        F t s a = jointSamplingProfile ρ φ (μ t) (z t) (p t) (G t) s a hZ hP) ∧
      Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2) ∧
      (∀ t s a, ‖F t s a‖ ≤ M) ∧
      (∀ t s, (∫ a, F t s a ∂depthMarginal μ₀ s) = 0) := by
  obtain ⟨MZ, MP, hMZ, hMP, hBounds⟩ := actualSamplingProfiles_memLp_of_compact hρ hReg h G
  obtain ⟨_,_,hG,_⟩ := h.sampling_characteristic_moduli hT hρ hReg hMom G hG0 hGD
  let ν := ρ.map Prod.fst
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  let qZ (t : Icc (0 : ℝ) T) (s : Depth) (a : Θ) :=
    forwardSamplingProfile φ (μ t) (z t) (G t) s a
  let qP (t : Icc (0 : ℝ) T) (s : Depth) (a : Θ) :=
    adjointSamplingProfile φ (μ t) (z t) (p t) (G t) s a
  let hZ (t : Icc (0 : ℝ) T) (s : Depth) (a : Θ) : MemLp (qZ t s a) 2 ν :=
    (hBounds t t.property s a).2.2.1
  let hP (t : Icc (0 : ℝ) T) (s : Depth) (a : Θ) : MemLp (qP t s a) 2 ρ :=
    (hBounds t t.property s a).2.2.2
  let F (t : Icc (0 : ℝ) T) (s : Depth) (a : Θ) : SamplingProfileSpace ρ :=
    jointSamplingProfile ρ φ (μ t) (z t) (p t) (G t) s a (hZ t s a) (hP t s a)
  have hActual (t : Icc (0:ℝ) T) (s : Depth) (a : Θ) :
      ∃ (hZ : MemLp (qZ t s a) 2 ν) (hP : MemLp (qP t s a) 2 ρ),
        F t s a = jointSamplingProfile ρ φ (μ t) (z t) (p t) (G t) s a hZ hP :=
    ⟨hZ t s a,hP t s a,rfl⟩
  obtain ⟨C,hC,hLip⟩ := actual_jointSamplingProfile_time_depth_label_modulus hT hρ hReg hMom h
    G hG0 hGD F hActual
  have hFc := continuous_samplingProfile_of_modulus F hC hLip
  have hFB : ∀ t s a, ‖F t s a‖ ≤ MZ+MP := by
    intro t s a
    have hZI : ‖(hZ t s a).toLp (qZ t s a)‖ ≤ MZ :=
      norm_toLp_le_of_bound ν _ hMZ (hBounds t t.property s a).1
    have hPI : ‖(hP t s a).toLp (qP t s a)‖ ≤ MP :=
      norm_toLp_le_of_bound ρ _ hMP (hBounds t t.property s a).2.1
    change ‖WithLp.toLp (2 : ℝ≥0∞) ((hZ t s a).toLp _, (hP t s a).toLp _)‖ ≤ _
    apply le_trans ?_ (add_le_add hZI hPI)
    let u := (hZ t s a).toLp (qZ t s a)
    let v := (hP t s a).toLp (qP t s a)
    let x : SamplingProfileSpace ρ := WithLp.toLp 2 (u, (0 : Lp Z 2 ρ))
    let y : SamplingProfileSpace ρ := WithLp.toLp 2 ((0 : Lp Z 2 (ρ.map Prod.fst)), v)
    change ‖WithLp.toLp (2 : ℝ≥0∞) (u,v)‖ ≤ ‖u‖ + ‖v‖
    have he : WithLp.toLp (2 : ℝ≥0∞) (u,v) = x + y := by
      apply WithLp.ofLp_injective
      simp [x, y]
    rw [he]
    simpa [x, y] using norm_add_le x y
  refine ⟨F,MZ+MP,add_nonneg hMZ hMP,hActual,hFc,hFB,?_⟩
  intro t s
  have hCo : Continuous (fun b : Θ => ((t,s),b)) := continuous_const.prodMk continuous_id
  have hCts : Continuous (F t s) := by
    simpa only [Function.comp_apply] using hFc.comp hCo
  have hInt : Integrable (F t s) (depthMarginal μ₀ s) :=
    Integrable.of_bound hCts.aestronglyMeasurable (MZ+MP)
      (Eventually.of_forall fun a => hFB t s a)
  apply integral_eq_zero_of_forall_integral_inner_eq_zero ℝ (F t s) hInt
  intro k
  obtain ⟨hCG,hLaw⟩ := hG t t.property s
  obtain ⟨hJCz, hJCp⟩ := actualSamplingProfiles_joint_continuous hReg h t t.property (G t) s hCG
  have hcz : ∀ x, (∫ a, qZ t s a x ∂depthMarginal μ₀ s) = 0 :=
    integral_forwardSamplingProfile_eq_zero hReg μ₀ (μ t) (G t) s
      hCG.measurable hLaw (z t)
  have hcp : ∀ xy, (∫ a, qP t s a xy ∂depthMarginal μ₀ s) = 0 :=
    integral_adjointSamplingProfile_eq_zero hReg μ₀ (μ t) (G t) s
      hCG.measurable hLaw (z t) (p t)
  have hProjZ := integral_inner_toLp_eq_zero_of_pointwise_centering (depthMarginal μ₀ s) ν
    (qZ t s) hJCz.measurable (hZ t s) (fun a => (hBounds t t.property s a).1) hcz
    (WithLp.ofLp k).1
  have hProjP := integral_inner_toLp_eq_zero_of_pointwise_centering (depthMarginal μ₀ s) ρ
    (qP t s) hJCp.measurable (hP t s) (fun a => (hBounds t t.property s a).2.1) hcp
    (WithLp.ofLp k).2
  simp_rw [← real_inner_comm k]
  change (∫ a, ⟪WithLp.toLp 2 ((hZ t s a).toLp _, (hP t s a).toLp _), k⟫_ℝ
    ∂depthMarginal μ₀ s) = 0
  simp only [WithLp.prod_inner_apply]
  rw [integral_add hProjZ.2 hProjP.2, hProjZ.1, hProjP.1, add_zero]

end CompositionalNetwork
