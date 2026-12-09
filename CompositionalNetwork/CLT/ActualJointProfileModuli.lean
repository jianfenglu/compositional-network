import CompositionalNetwork.CLT.JointProfileReadout
import CompositionalNetwork.CLT.ProfileSecants
import CompositionalNetwork.CLT.ActualProfileDataModuli
import CompositionalNetwork.CLT.ActualSamplingCharacteristicModuli

/-! Actual joint time, depth, and label control for the Hilbert profile. -/
namespace CompositionalNetwork
open MeasureTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace

private theorem norm_toLp_sub_le_of_ae
    {A H : Type*} [MeasurableSpace A] [NormedAddCommGroup H] {ν : Measure A}
    [IsProbabilityMeasure ν] {f g : A → H}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᵐ x ∂ν, ‖f x - g x‖ ≤ M) :
    ‖hf.toLp f - hg.toLp g‖ ≤ M := by
  rw [← hf.toLp_sub hg]
  have h : ∀ᵐ x ∂ν, ‖(hf.sub hg).toLp (f-g) x‖ ≤ M := by
    filter_upwards [(hf.sub hg).coeFn_toLp, hb] with x hx hx'
    rw [hx]
    exact hx'
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hM h

private theorem norm_l2prod_le_sum {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (u : E) (v : F) : ‖WithLp.toLp (2 : ℝ≥0∞) (u,v)‖ ≤ ‖u‖ + ‖v‖ := by
  let x := WithLp.toLp (2 : ℝ≥0∞) (u, (0 : F))
  let y := WithLp.toLp (2 : ℝ≥0∞) ((0 : E), v)
  have h : WithLp.toLp (2 : ℝ≥0∞) (u,v) = x+y := by
    apply WithLp.ofLp_injective
    simp [x, y]
  rw [h]
  simpa [x,y] using norm_add_le x y

variable {X Z Θ : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable [MeasurableSpace (Z →L[ℝ] Z)] [BorelSpace (Z →L[ℝ] Z)]
  [SecondCountableTopology (Z →L[ℝ] Z)]

set_option maxHeartbeats 900000 in
/-- Equation (166)–(167) for the actual continuum solutions and the
original same-path initialization. The constants are independent of
both times, both depths, and both labels. -/
theorem actual_jointSamplingProfile_time_depth_label_modulus
    {T : ℝ} (hT : 0 ≤ T) {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ]
    (hρ : IsCompact ρ.support) {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀] (hMom : InitialPathMoment μ₀)
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (G : ℝ → Depth → Θ → Θ)
    (hG0 : ∀ s a, G 0 s a = a)
    (hGD : ∀ s a t, t ∈ Icc (0 : ℝ) T → HasDerivWithinAt (fun u => G u s a)
      (continuumCoordinateVelocity ρ φ (z t) (p t) s (G t s a)) (Icc 0 T) t)
    (F : Icc (0 : ℝ) T → Depth → Θ → SamplingProfileSpace ρ)
    (hF : ∀ t : Icc (0 : ℝ) T, ∀ s a, ∃
        (hZ : MemLp (forwardSamplingProfile φ (μ t) (z t) (G t) s a) 2 (ρ.map Prod.fst))
        (hP : MemLp (adjointSamplingProfile φ (μ t) (z t) (p t) (G t) s a) 2 ρ),
        F t s a = jointSamplingProfile ρ φ (μ t) (z t) (p t) (G t) s a hZ hP) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t t' : Icc (0 : ℝ) T) (s r : Depth) (a b : Θ),
      ‖F t s a - F t' r b‖ ≤ C * (|(t:ℝ)-(t':ℝ)|+|(s:ℝ)-(r:ℝ)|+dist a b) := by
  let ν := ρ.map Prod.fst
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  obtain ⟨CZ, CP, M, hCZ, hCP, hM, hData⟩ := h.data_profiles_depth_time_moduli hρ hReg
  obtain ⟨A,hA,hGc,hGm⟩ := h.sampling_characteristic_moduli hT hρ hReg hMom G hG0 hGD
  let C₀ := (K : ℝ)*(CZ+A)
  let C₁ := 2*C₀*M + 2*(K : ℝ)*CP
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  refine ⟨2*C₀+C₁, by positivity, ?_⟩
  intro t t' s r a b
  let Δ := |(t:ℝ)-(t':ℝ)|+|(s:ℝ)-(r:ℝ)|
  let δ := Δ+‖a-b‖
  have hΔ : 0 ≤ Δ := by dsimp [Δ]; positivity
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hd : Δ ≤ δ := le_add_of_nonneg_right (norm_nonneg _)
  obtain ⟨hZ, hP⟩ := hData t t.property t' t'.property s r
  obtain ⟨hGD₀, hInt, hDist⟩ := hGm t t.property t' t'.property s r
  have hGa : ‖G t s a - G t' r b‖ ≤ A*δ := hGD₀ a b
  let e (u : Icc (0:ℝ) T) (v : Depth) (γ : ParameterPath Θ) := G u v (γ v)
  have he (u : Icc (0:ℝ) T) (v : Depth) : Measurable (e u v) :=
    ((hGc u u.property v).1.comp (continuous_eval_const v)).measurable
  have hLaw (u : Icc (0:ℝ) T) (v : Depth) :
      depthMarginal (μ u) v = μ₀.map (e u v) :=
    (hGc u u.property v).2.trans
      (Measure.map_map (hGc u u.property v).1.measurable (measurable_depthEval v))
  have hF₀ (w : Z) (q : Θ) : ‖φ w q‖ ≤ (K : ℝ)*‖w‖ := by
    simpa only [hReg.zero q, sub_zero] using (hReg.state_lipschitz q).norm_sub_le w 0
  have hIf (u : Icc (0:ℝ) T) (v : Depth) (w : Z) : Integrable (fun γ => φ w (e u v γ)) μ₀ :=
    Integrable.of_bound (((hReg.parameter_lipschitz w).continuous.measurable.comp (he u v)).aestronglyMeasurable)
      _ (Eventually.of_forall fun γ => hF₀ w (e u v γ))
  have hIj (u : Icc (0:ℝ) T) (v : Depth) (w : Z) :
      Integrable (fun γ => continuumStatePartial φ w (e u v γ)) μ₀ :=
    Integrable.of_bound (((hReg.statePartial_parameter_lipschitz w).continuous.measurable.comp (he u v)).aestronglyMeasurable)
      _ (Eventually.of_forall fun γ => hReg.state_bound w (e u v γ))
  have hAf (u : Icc (0:ℝ) T) (v : Depth) (w : Z) :
      averagedResidual φ (μ u) v w = ∫ γ, φ w (e u v γ) ∂μ₀ := by
    rw [averagedResidual_eq_marginal φ (μ u) v w (hReg.parameter_lipschitz w).continuous, hLaw]
    exact integral_map (he u v).aemeasurable (hReg.parameter_lipschitz w).continuous.aestronglyMeasurable
  have hAj (u : Icc (0:ℝ) T) (v : Depth) (w : Z) :
      averagedStateJacobian φ (μ u) v w = ∫ γ, continuumStatePartial φ w (e u v γ) ∂μ₀ := by
    rw [averagedStateJacobian_eq_marginal φ (μ u) v w
      (hReg.statePartial_parameter_lipschitz w).continuous, hLaw]
    exact integral_map (he u v).aemeasurable (hReg.statePartial_parameter_lipschitz w).continuous.aestronglyMeasurable
  have hSecf (w w' : Z) :
      ‖averagedResidual φ (μ t) s w - averagedResidual φ (μ t') r w'‖ ≤
        (K : ℝ)*(‖w-w'‖+A*Δ) := by
    rw [hAf, hAf]
    exact (norm_integral_two_input_sub_le μ₀ hReg.state_lipschitz hReg.parameter_lipschitz
      w w' (e t s) (e t' r) (hIf _ _ _) (hIf _ _ _) hInt).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hDist) K.coe_nonneg)
  have hSecj (w w' : Z) :
      ‖averagedStateJacobian φ (μ t) s w - averagedStateJacobian φ (μ t') r w'‖ ≤
        (K : ℝ)*(‖w-w'‖+A*Δ) := by
    rw [hAj, hAj]
    exact (norm_integral_two_input_sub_le μ₀ hReg.statePartial_state_lipschitz
      hReg.statePartial_parameter_lipschitz w w' (e t s) (e t' r)
      (hIj _ _ _) (hIj _ _ _) hInt).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hDist) K.coe_nonneg)
  have hJNorm (w : Z) : ‖averagedStateJacobian φ (μ t') r w‖ ≤ (K : ℝ) := by
    letI : IsProbabilityMeasure (μ t') := h.isProbabilityMeasure t'
    exact continuumJacobian_norm_le φ _ hReg.state_bound _ _
  have hSample (x : X) (hx : ‖z t s x-z t' r x‖≤CZ*Δ) :
      (K:ℝ)*(‖z t s x-z t' r x‖+‖G t s a-G t' r b‖) ≤ C₀*δ := by
    apply (mul_le_mul_of_nonneg_left (add_le_add
      (hx.trans (mul_le_mul_of_nonneg_left hd hCZ)) hGa) K.coe_nonneg).trans_eq
    dsimp [C₀]
    ring
  have hAvg (x : X) (hx : ‖z t s x-z t' r x‖≤CZ*Δ) :
      (K:ℝ)*(‖z t s x-z t' r x‖+A*Δ) ≤ C₀*δ := by
    apply (mul_le_mul_of_nonneg_left (add_le_add
      (hx.trans (mul_le_mul_of_nonneg_left hd hCZ)) (mul_le_mul_of_nonneg_left hd hA)) K.coe_nonneg).trans_eq
    dsimp [C₀]
    ring
  obtain ⟨hz₁,hp₁,hF₁⟩ := hF t s a
  obtain ⟨hz₂,hp₂,hF₂⟩ := hF t' r b
  have hFB : ∀ᵐ x ∂ν, ‖forwardSamplingProfile φ (μ t) (z t) (G t) s a x -
      forwardSamplingProfile φ (μ t') (z t') (G t') r b x‖ ≤ (2*C₀)*δ := by
    filter_upwards [hZ] with x hx
    exact (norm_forwardSamplingProfile_sub_le hReg _ _ _ _ _ _ _ _ _ _ x).trans
      ((add_le_add (hSample x hx) ((hSecf _ _).trans (hAvg x hx))).trans_eq (by ring))
  have hPB : ∀ᵐ xy ∂ρ, ‖adjointSamplingProfile φ (μ t) (z t) (p t) (G t) s a xy -
      adjointSamplingProfile φ (μ t') (z t') (p t') (G t') r b xy‖ ≤ C₁*δ := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hZ, hP] with xy hx hp
    apply (norm_adjointSamplingProfile_sub_le hReg _ _ _ _ _ _ _ _ _ _ _ _ xy (hJNorm _)).trans
    have hsum := add_le_add (hSample xy.1 hx) ((hSecj _ _).trans (hAvg xy.1 hx))
    have hmul := mul_le_mul hsum hp.2 (norm_nonneg _) (add_nonneg (mul_nonneg hC₀ hδ) (mul_nonneg hC₀ hδ))
    have hpδ := hp.1.trans (mul_le_mul_of_nonneg_left hd hCP)
    apply (add_le_add hmul (mul_le_mul_of_nonneg_left hpδ (by positivity))).trans_eq
    dsimp [C₁]
    ring
  have hDz := norm_toLp_sub_le_of_ae hz₁ hz₂ (mul_nonneg (by positivity) hδ) hFB
  have hDp := norm_toLp_sub_le_of_ae hp₁ hp₂ (mul_nonneg hC₁ hδ) hPB
  rw [hF₁, hF₂]
  rw [dist_eq_norm]
  change ‖WithLp.toLp (2 : ℝ≥0∞) ((hz₁.toLp _ - hz₂.toLp _), (hp₁.toLp _ - hp₂.toLp _))‖ ≤ _
  exact (norm_l2prod_le_sum _ _).trans ((add_le_add hDz hDp).trans_eq (by change _ = (2*C₀+C₁)*δ; ring))

end CompositionalNetwork
