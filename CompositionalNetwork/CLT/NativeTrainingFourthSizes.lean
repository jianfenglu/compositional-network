import CompositionalNetwork.CLT.NativeTrainingFourthEnvelopeConversion
import CompositionalNetwork.CLT.NativeTrainingHilbertData

/-! C.9 to C.12: the actual three fourth moments give one measurable size
bound for all the native Taylor rows, without assigning a law to an
uncountable supremum. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] [ProperSpace Θ]
  [MeasurableSpace (Z →L[ℝ] Z)] [BorelSpace (Z →L[ℝ] Z)] [SecondCountableTopology (Z →L[ℝ] Z)]
variable {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
  {V : X →L[ℝ] Z} {φ : Z → Θ → Z} {hφ : ContDiff ℝ 1 (Function.uncurry φ)}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
  (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
  {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
  (N : NativeFluctuationFamily T ρ hρ V φ hφ z p)

set_option maxHeartbeats 1500000 in
include h hReg in
theorem nativeTraining_actualFourthSizes
    (hT : 0 ≤ T) (hMom : InitialPathMoment μ₀) :
    ∃ (A : ℝ) (E : (L : ℕ+) → (Fin L → Θ) → ℝ≥0∞), 0 ≤ A ∧
      (∀ L : ℕ+, Measurable (E L)) ∧
      (∀ L : ℕ+, (∫⁻ a, E L a ∂independentInitializationLaw L μ₀) ≤ ENNReal.ofReal A) ∧
      (∀ L : ℕ+, ∀ᵐ a ∂independentInitializationLaw L μ₀,
        ∀ (t : Icc (0:ℝ) T) (j : Fin L),
        let hDiff : ∀ a, Differentiable ℝ (fun z => φ z a) := fun b =>
          hφ.differentiable_one.comp (differentiable_id.prodMk (differentiable_const (c:=b)))
        let g := forwardGridFluctuation L V φ (N.trained L t a) (z t) j.castSucc
        let v (xy : X × Z) := adjointGridFluctuation L V φ hDiff
          (N.trained L t a) (p t) j.succ xy.1 xy.2
        let q := parameterGridFluctuation L (N.trained L t a) (N.auxVector L t a) j
        1+lpNorm g 4 (ρ.map Prod.fst)^2+‖q‖^2+lpNorm v 4 ρ ^2 ≤
          1+3*Real.sqrt (E L a).toReal) := by
  obtain ⟨A,hA,hEnv⟩ := nativeFluctuation_measurable_fourthEnvelope hT hρ hReg hMom h N
  choose E hEm hEq hEI using hEnv
  refine ⟨A,E,hA,hEm,hEI,?_⟩
  intro L
  have hEa : ∀ᵐ a ∂independentInitializationLaw L μ₀, E L a < ⊤ :=
    ae_lt_top (hEm L) (ne_of_lt ((hEI L).trans_lt ENNReal.ofReal_lt_top))
  filter_upwards [hEa,hEq L] with a htop hb
  intro t j
  let hDiff : ∀ a, Differentiable ℝ (fun z => φ z a) := fun b =>
    hφ.differentiable_one.comp (differentiable_id.prodMk (differentiable_const (c:=b)))
  let g0 := forwardGridFluctuation L V φ (N.trained L t a) (z t)
  let v0 (i : Fin (L.val+1)) (xy : X × Z) := adjointGridFluctuation L V φ hDiff
    (N.trained L t a) (p t) i xy.1 xy.2
  let q0 := parameterGridFluctuation L (N.trained L t a) (N.auxVector L t a)
  let A₀ (i : Fin (L.val+1)) := ∫⁻ x, ENNReal.ofReal (‖g0 i x‖^4) ∂ρ.map Prod.fst
  let A₁ (i : Fin (L.val+1)) := ∫⁻ xy, ENNReal.ofReal (‖v0 i xy‖^4) ∂ρ
  let A₂ (j : Fin L) := ENNReal.ofReal (‖q0 j‖^4)
  have he : (⨆ i, A₀ i)+(⨆ i, A₁ i)+(⨆ j, A₂ j) ≤ E L a :=
    (le_iSup _ t).trans hb
  have h₀ : A₀ j.castSucc ≤ E L a := (le_iSup _ j.castSucc).trans
    (le_self_add.trans (le_self_add.trans he))
  have h₁ : A₁ j.succ ≤ E L a := (le_iSup _ j.succ).trans
    (le_add_self.trans (le_self_add.trans he))
  have h₂ : A₂ j ≤ E L a := (le_iSup _ j).trans (le_add_self.trans he)
  have hg := (nativeGridFluctuation_memLp_of_compact hρ h hReg t L
    (N.trained L t a) hDiff j.castSucc 4).1
  have hv := (nativeGridFluctuation_memLp_of_compact hρ h hReg t L
    (N.trained L t a) hDiff j.succ 4).2
  have hG := native_sq_le_sqrt_fourthEnvelope htop ((native_lpNorm_fourth_eq_lintegral hg).trans_le h₀)
  have hH := native_sq_le_sqrt_fourthEnvelope htop ((native_lpNorm_fourth_eq_lintegral hv).trans_le h₁)
  have hQ := native_sq_le_sqrt_fourthEnvelope htop h₂
  change 1+lpNorm (g0 j.castSucc) 4 (ρ.map Prod.fst)^2+‖q0 j‖^2+lpNorm (v0 j.succ) 4 ρ ^2 ≤ _
  linarith

end CompositionalNetwork.CLT
