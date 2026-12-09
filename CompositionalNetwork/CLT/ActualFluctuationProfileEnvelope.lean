import CompositionalNetwork.CLT.ActualFluctuationDepthDefects
import CompositionalNetwork.CLT.NativeFluctuationFamily

/-! Exact C.9 training comparison driven by the population raw envelope. -/
namespace CompositionalNetwork
open MeasureTheory Set Filter
open scoped NNReal

variable {X Z Θ : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] [ProperSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable [MeasurableSpace (Z →L[ℝ] Z)] [BorelSpace (Z →L[ℝ] Z)]
  [SecondCountableTopology (Z →L[ℝ] Z)]

/-- Uniform native profile bounds after the parameter error has been paid.
The raw path envelope and the layer-maximum parameter error occur linearly. -/
theorem actual_gridProfiles_bound_of_envelope
    {T : ℝ} (hT : 0 ≤ T) {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ]
    (hρ : IsCompact ρ.support) {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀] (hMom : InitialPathMoment μ₀)
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (F : NativeFluctuationFamily T ρ hρ V φ (hReg.smooth.of_le (by decide)) z p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ+) (a : Fin L → Θ) (W : X × Z → ℝ) (Q : ℝ),
      0 ≤ Q →
      (∀ (t : ℝ), t ∈ Icc (0:ℝ) T → ∀ j : Fin L,
        ‖parameterGridFluctuation L (F.trained L t a) (F.auxVector L t a) j‖ ≤ Q) →
      (∀ᵐ xy ∂ρ, 0 ≤ W xy ∧ ∀ (t : ℝ) (_ : t ∈ Icc (0:ℝ) T) (i : Fin (L.val+1)),
        ‖forwardRawGridNoise L φ (μ t) (z t) (F.auxVector L t a) i xy.1‖ ≤ W xy ∧
        ‖adjointRawGridNoise L φ (μ t) (z t) (p t) (F.auxVector L t a) i xy.1 xy.2‖ ≤ W xy) →
      ∀ᵐ xy ∂ρ, ∀ t : ℝ, t ∈ Icc (0:ℝ) T → ∀ i : Fin (L.val+1),
        ‖forwardGridFluctuation L V φ (F.trained L t a) (z t) i xy.1‖ ≤ C*(1+Q+W xy) ∧
        ‖adjointGridFluctuation L V φ
          (fun a => (hReg.smooth.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.comp
            (differentiable_id.prodMk (differentiable_const (c := a))))
          (F.trained L t a) (p t) i xy.1 xy.2‖ ≤ C*(1+Q+W xy) := by
  obtain ⟨DF,DP,DD,M,hDF,hDP,hDD,hM,hDepth⟩ :=
    actual_fluctuation_depthDefects hT hρ hReg hMom h
  let hdφ := fun a => (hReg.smooth.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.comp
    (differentiable_id.prodMk (differentiable_const (c := a)))
  let k := (K:ℝ)
  let E := Real.exp (k+1)
  let Bf := 1+E*(k+DF)
  let Bp := 2+E*(Bf+2*k+k*M*(Bf+1)+k*DP+DD)
  have hk : 0 ≤ k := K.coe_nonneg
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hBf : 0 ≤ Bf := by dsimp [Bf]; positivity
  have hBp : 0 ≤ Bp := by dsimp [Bp]; positivity
  refine ⟨max Bf Bp,hBf.trans (le_max_left _ _),?_⟩
  intro L a W q hq hQ hW
  filter_upwards [hW,ρ.support_mem_ae] with xy hw hxy
  intro u hu i
  let θ := F.trained L u a
  let a' := F.auxVector L u a
  have hx : xy.1 ∈ (ρ.map Prod.fst).support := by
    rw [Measure.support_eq_forall_isOpen]
    intro U hUx hU
    rw [Measure.map_apply measurable_fst hU.measurableSet]
    exact (Measure.mem_support_iff_forall _).mp hxy _ ((hU.preimage continuous_fst).mem_nhds hUx)
  let U := 1+q+W xy
  have hU : 0 ≤ U := by dsimp [U]; linarith only [hq,hw.1]
  have hmW : W xy ≤ U := by dsimp [U]; linarith only [hq]
  have hmq : q ≤ U := by dsimp [U]; linarith only [hw.1]
  have hU1 : 1 ≤ U := by dsimp [U]; linarith only [hq,hw.1]
  obtain ⟨hPM,hCell⟩ := hDepth u hu
  have hzB := forwardGridFluctuation_bound_of_forcing hReg h u hu L θ a' xy.1
    hw.1 hq hDF (fun j => (hw.2 u hu j).1) (hQ u hu) (fun j => (hCell L j).1 xy.1 hx)
  have hZ : ∀ j, ‖forwardGridFluctuation L V φ θ (z u) j xy.1‖ ≤ Bf*U := by
    intro j
    apply (hzB j).trans
    change W xy + E*(k*W xy+k*q+DF) ≤ Bf*U
    have hSum : k*W xy+k*q+DF ≤ (k+DF)*U := by
      have hWq : W xy+q ≤ U := by dsimp [U]; linarith
      have h₁ := mul_le_mul_of_nonneg_left hWq hk
      have h₂ := mul_le_mul_of_nonneg_left hU1 hDF
      nlinarith only [h₁,h₂]
    exact ((add_le_add hmW (mul_le_mul_of_nonneg_left hSum hE))).trans_eq
      (by dsimp [Bf]; ring)
  have hpB := adjointGridFluctuation_bound_of_forcing hReg h u hu L θ a' hdφ xy.1 xy.2
    hw.1 hq hDD hDP hM (mul_nonneg hBf hU) (fun j => (hw.2 u hu j).2) (hQ u hu) hZ
    (fun j => hPM ⟨_,llnDepthGrid_mem_unitInterval L j⟩ xy hxy)
    (fun j => ((hCell L j).2 xy hxy).1) (fun j => ((hCell L j).2 xy hxy).2)
  have hP : ‖adjointGridFluctuation L V φ hdφ θ (p u) i xy.1 xy.2‖ ≤ Bp*U := by
    apply (hpB _).trans
    change 2*W xy + E*(Bf*U+k*(2*W xy)+k*M*(Bf*U+q)+k*DP+DD) ≤ _
    have h₁ := mul_le_mul_of_nonneg_left hmW (by norm_num : (0:ℝ) ≤ 2)
    have h₂ := mul_le_mul_of_nonneg_left h₁ hk
    have h₃ := mul_le_mul_of_nonneg_left (add_le_add (le_refl (Bf*U)) hmq) (mul_nonneg hk hM)
    have h₄ := mul_le_mul_of_nonneg_left hU1 (mul_nonneg hk hDP)
    have h₅ := mul_le_mul_of_nonneg_left hU1 hDD
    dsimp only [Bp]
    have hi : Bf*U+k*(2*W xy)+k*M*(Bf*U+q)+k*DP+DD ≤
        (Bf+2*k+k*M*(Bf+1)+k*DP+DD)*U := by nlinarith only [h₂,h₃,h₄,h₅]
    nlinarith only [h₁,mul_le_mul_of_nonneg_left hi hE]
  exact ⟨(hZ i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hU),
    hP.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hU)⟩

end CompositionalNetwork
