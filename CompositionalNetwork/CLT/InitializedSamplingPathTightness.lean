import CompositionalNetwork.CLT.NativeSamplingPath
import CompositionalNetwork.CLT.NativeSamplingEighthIncrements
import CompositionalNetwork.CLT.InitializedSamplingCompactContainment
import CompositionalNetwork.CLT.DyadicPathTightness

/-! Uniform tightness of the native independent forcing paths on the
closed training-time/depth rectangle. -/
namespace CompositionalNetwork
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal

variable {Θ H : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A deterministic bound at one width, used only for integrability. -/
theorem norm_initializedSamplingField_le {𝒯 : Type*} (L : ℕ+)
    (F : 𝒯 → Depth → Θ → H) {M : ℝ} (hB : ∀ t s a, ‖F t s a‖ ≤ M)
    (t : 𝒯) (s : ℝ) (a : Fin L → Θ) :
    ‖initializedSamplingField L F t s a‖ ≤ |(Real.sqrt (L.val:ℝ))⁻¹| *(L.val*M) := by
  unfold initializedSamplingField finiteSamplingField
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (abs_nonneg _)
  calc
    _ ≤ ∑ _ : Fin L, M := Finset.sum_le_sum fun i _ => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (forcingWeight_nonneg L i s)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (forcingWeight_le_one L i s)).trans (hB _ _ _)
    _ = _ := by simp [nsmul_eq_mul]

variable [NormedAddCommGroup Θ] [MeasurableSpace Θ] [BorelSpace Θ]
theorem integrable_samplingPath_increment_eighth [SecondCountableTopology Θ] {T : ℝ} (hT : 0 ≤ T) (L : ℕ+)
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (F : Icc (0:ℝ) T → Depth → Θ → H)
    (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    {M : ℝ} (hB : ∀ t s a, ‖F t s a‖ ≤ M) (x y : SamplingSquare) :
    Integrable (fun a => dist (initializedSamplingPath hT L F hF a x)
      (initializedSamplingPath hT L F hF a y)^8) (independentInitializationLaw L μ₀) := by
  let B := |(Real.sqrt (L.val:ℝ))⁻¹| *(L.val*M)
  have hC : Continuous (initializedSamplingPath hT L F hF) :=
    continuous_initializedSamplingPath hT L F hF
  apply Integrable.of_bound ((((continuous_eval_const x).comp hC).dist
    ((continuous_eval_const y).comp hC)).pow _).aestronglyMeasurable ((B+B)^8)
  exact Eventually.of_forall fun a => by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg dist_nonneg _), dist_eq_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (norm_initializedSamplingField_le L F hB _ _ _)
        (norm_initializedSamplingField_le L F hB _ _ _))) _

variable [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

private theorem samplingMesh_le_one (n : ℕ) : ((2:ℝ)^n)⁻¹ ≤ 1 :=
  (inv_le_one₀ (show 0 < (2:ℝ)^n by positivity)).2 (one_le_pow₀ (by norm_num))

/-- On each native grid edge only one physical coordinate moves, so the
eighth-moment bound keeps exactly the fourth power of the mesh. -/
theorem initializedSamplingPath_edge_eighthMoment_le {T : ℝ} (hT : 0 ≤ T)
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (F : Icc (0:ℝ) T → Depth → Θ → H)
    (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hB : ∀ t s a, ‖F t s a‖ ≤ M) (hC₀ : ∀ t s, Continuous (F t s))
    (h0 : ∀ t s k, (∫ a, ⟪F t s a,k⟫_ℝ ∂depthMarginal μ₀ s) = 0)
    (hLip : ∀ t u : Icc (0:ℝ) T, ∀ s : Depth, ∀ a,
      ‖F t s a-F u s a‖ ≤ C*|(t:ℝ)-(u:ℝ)|)
    (L : ℕ+) (n : ℕ) (e : samplingGridEdge n) :
    (∫ a, dist (initializedSamplingPath hT L F hF a (samplingGridEdgeEnds n e).1)
      (initializedSamplingPath hT L F hF a (samplingGridEdgeEnds n e).2)^8
      ∂independentInitializationLaw L μ₀) ≤
      (hilbertEvenMomentConstant 4*(M^8+(C*T)^8))*((2:ℝ)^n)⁻¹^4 := by
  have hK : 0 ≤ hilbertEvenMomentConstant 4 :=
    zero_le_one.trans (hilbert_evenMoment_independent_sum (Ω:=Fin L→Θ) (H:=H) (ι:=Fin L) 4).1
  let m : ℝ := ((2:ℝ)^n)⁻¹
  have hm : 0 ≤ m := by dsimp [m]; positivity
  rcases e with ⟨b,j,k⟩
  cases b
  · let t := samplingPhysicalTime hT (dyadicGridPoint n k)
    let s := dyadicGridPoint n j.castSucc
    let r := dyadicGridPoint n j.succ
    have hsr : |(s:ℝ)-(r:ℝ)| = m := dist_dyadicGridPoint_castSucc_succ n j
    have h := initializedSamplingField_depth_eighthMoment_le L μ₀ F hM hB hC₀ h0 t s r
    change (∫ a, dist (initializedSamplingField L F t s a)
      (initializedSamplingField L F t r a)^8 ∂independentInitializationLaw L μ₀) ≤ _
    simp only [← pow_mul, hsr] at h
    simp only [dist_eq_norm]
    apply h.trans
    calc
      _ = (hilbertEvenMomentConstant 4*M^8)*m^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (show M^8 ≤ M^8+(C*T)^8 by
          exact le_add_of_nonneg_right (pow_nonneg (mul_nonneg hC hT) _)) hK) (pow_nonneg hm _)
  · let s := dyadicGridPoint n k
    let t := samplingPhysicalTime hT (dyadicGridPoint n j.castSucc)
    let u := samplingPhysicalTime hT (dyadicGridPoint n j.succ)
    have htu : |(t:ℝ)-(u:ℝ)| = T*m := by
      dsimp only [t,u]
      rw [abs_sub_samplingPhysicalTime,dist_dyadicGridPoint_castSucc_succ]
    have h := initializedSamplingField_time_eighthMoment_le L μ₀ F hB hC₀ h0 t u s
      (D:=C*T*m) (by positivity) (fun r a => by simpa only [htu,mul_assoc] using hLip t u r a)
    change (∫ a, dist (initializedSamplingField L F t s a)
      (initializedSamplingField L F u s a)^8 ∂independentInitializationLaw L μ₀) ≤ _
    simp only [← pow_mul] at h
    simp only [dist_eq_norm]
    apply h.trans
    calc
      _ = (hilbertEvenMomentConstant 4*(C*T)^8)*m^8 := by ring
      _ ≤ (hilbertEvenMomentConstant 4*(C*T)^8)*m^4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hm (samplingMesh_le_one n) (by decide)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (show (C*T)^8 ≤ M^8+(C*T)^8 by
          exact le_add_of_nonneg_left (pow_nonneg hM _)) hK) (pow_nonneg hm _)

/-- The independent initial labels generate uniformly tight path laws,
without any use of the Gaussian limit or a priori path-space moment bound. -/
theorem initializedSamplingPath_compact_containment [SecondCountableTopology Θ] {T : ℝ} (hT : 0 ≤ T)
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀] (hMom : InitialPathMoment μ₀)
    (F : Icc (0:ℝ) T → Depth → Θ → H)
    (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hB : ∀ t s a, ‖F t s a‖ ≤ M) (hC₀ : ∀ t s, Continuous (F t s))
    (h0 : ∀ t s k, (∫ a, ⟪F t s a,k⟫_ℝ ∂depthMarginal μ₀ s) = 0)
    (hLip : ∀ t u : Icc (0:ℝ) T, ∀ s r : Depth, ∀ a b,
      ‖F t s a-F u r b‖ ≤ C*(|(t:ℝ)-(u:ℝ)|+|(s:ℝ)-(r:ℝ)|+dist a b))
    {η : ℝ} (hη : 0 < η) :
    ∃ K : Set C(SamplingSquare,H), IsCompact K ∧
      ∀ L : ℕ+, (@Measure.map _ _ _ (borel _) (initializedSamplingPath hT L F hF)
        (independentInitializationLaw L μ₀)) Kᶜ ≤ ENNReal.ofReal η := by
  letI : MeasurableSpace C(SamplingSquare,H) := borel _
  letI : BorelSpace C(SamplingSquare,H) := ⟨rfl⟩
  have hK : 0 ≤ hilbertEvenMomentConstant 4 :=
    zero_le_one.trans (hilbert_evenMoment_independent_sum (Ω:=Fin (1:ℕ+)→Θ) (H:=H)
      (ι:=Fin (1:ℕ+)) 4).1
  refine continuousPath_compact_containment_of_eighth_edges
    (fun L : ℕ+ => independentInitializationLaw L μ₀) (fun L => initializedSamplingPath hT L F hF)
    (fun L => (continuous_initializedSamplingPath hT L F hF).measurable) ?_
    (M:=hilbertEvenMomentConstant 4*(M^8+(C*T)^8)) (by positivity)
    (fun L n e => integrable_samplingPath_increment_eighth hT L μ₀ F hF hB _ _)
    (fun L n e => initializedSamplingPath_edge_eighthMoment_le hT μ₀ F hF hM hC hB hC₀ h0
      (fun t u s a => by simpa using hLip t u s s a a) L n e) hη
  intro x ε hε
  let t := samplingPhysicalTime hT x.1
  obtain ⟨K,hK',hbound⟩ := initializedSamplingField_pointwise_compact_containment μ₀ hMom F hM
    hB hC₀ h0 t (C:=C) (fun s r a b => by simpa using hLip t t s r a b) hε
  refine ⟨K,hK',fun L => ?_⟩
  have hmeas : Measurable (initializedSamplingField L F t x.2) :=
    ((continuous_eval_const x).comp (continuous_initializedSamplingPath hT L F hF)).measurable
  have hh := hbound L x.2
  rw [Measure.map_apply hmeas hK'.isClosed.measurableSet.compl] at hh
  exact hh

end CompositionalNetwork
