import CompositionalNetwork.CLT.NativeTrainingAllDepthComparison
import CompositionalNetwork.CLT.NativeTrainingSixEventLimit
import CompositionalNetwork.CLT.NativeTrainingFourthSizes
import CompositionalNetwork.CLT.NativeWeightedJointBound

/-! Lemma 4.4 terminal probability step for original initialized
networks, with affine state paths on all continuous depths. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter PhysicalResponseModel
open scoped ENNReal NNReal Topology BigOperators

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] [ProperSpace Θ]
  [MeasurableSpace (Z →L[ℝ] Z)] [BorelSpace (Z →L[ℝ] Z)] [SecondCountableTopology (Z →L[ℝ] Z)]
variable {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
  {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
  (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
  {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
  (N : NativeFluctuationFamily T ρ hρ V φ (hReg.smooth.of_le (by decide)) z p)
  (m : PhysicalResponseModel T ρ φ μ₀ μ z p)

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 1200000 in
theorem nativeTraining_lemma44_nodeLimit (hT : 0 < T) (hMom : InitialPathMoment μ₀)
    (K₃ : ℝ≥0) (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (hZZ : ∀ q, ‖stateStatePartial φ q‖ ≤ (K : ℝ))
    (hZΘ : ∀ q, ‖parameterStatePartial φ q‖ ≤ (K : ℝ))
    (hΘΘ : ∀ q, ‖parameterParameterPartial φ q‖ ≤ (K : ℝ)) :
    ∃ (F : Icc (0:ℝ) T → Depth → Θ → SamplingProfileSpace ρ)
      (hFc : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2)),
      (∀ (t : Icc (0:ℝ) T) s a, ∃
        (hZ : MemLp (forwardSamplingProfile φ (μ t) (z t) (m.G t) s a) 2 (ρ.map Prod.fst))
        (hP : MemLp (adjointSamplingProfile φ (μ t) (z t) (p t) (m.G t) s a) 2 ρ),
        F t s a = jointSamplingProfile ρ φ (μ t) (z t) (p t) (m.G t) s a hZ hP) ∧
      (∀ ε > (0:ℝ),
        Tendsto (fun n : ℕ => let L : ℕ+ := ⟨n+1,Nat.succ_pos _⟩
          independentInitializationLaw L μ₀ {a | ∃ (t : Icc (0:ℝ) T) (r : Depth),
            ε ≤ nativeTrainingJointErrorAt hρ h hReg N m hT.le
              (physicalForcingOfSamplingPath (initializedPhysicalSamplingPath hT.le L F hFc a)) L a t r})
          atTop (𝓝 0)) := by
  obtain ⟨F,hFc,_,M,S,hC,hD,hCB,hDB,_,hF,_,hUniform⟩ :=
    nativeWeightedFive_uniform_vanishing hT.le hρ K K₃ hReg hMom h₃ hK₃ hZZ hZΘ h m
  obtain ⟨B,hB,hFB⟩ := exists_bound_literalJointSamplingProfile hT.le hρ hReg hMom h
    m.G m.characteristic_zero m.characteristic_deriv F hF
  obtain ⟨C,hC₀,hCmp⟩ := nativeTraining_actualErrorComparison hρ h hReg N m hT hMom K₃ h₃ hK₃
    hZZ hZΘ hΘΘ F hFc hF B hB hFB M S hC hD hCB hDB
  obtain ⟨D,hD₀,hDpt⟩ := m.nativeSamplingResponse_riemannRate hT.le hρ h K hReg hMom K₃ h₃ hK₃
    hZZ hZΘ hΘΘ F hFc B hB hFB
  obtain ⟨A,E,_,hEm,hEI,hSize⟩ := nativeTraining_actualFourthSizes hρ h hReg N hT.le hMom
  let L (n : ℕ) : ℕ+ := ⟨n+1,Nat.succ_pos _⟩
  let Ω (n : ℕ) := Fin (L n) → Θ
  let law (n : ℕ) : Measure (Ω n) := independentInitializationLaw (L n) μ₀
  letI : ∀ n, IsProbabilityMeasure (law n) := fun n => by dsimp [law]; infer_instance
  let d (n : ℕ) := (Real.sqrt ((L n).val:ℝ))⁻¹
  let BLoc (n : ℕ) (a : Ω n) := d n*(2+3*Real.sqrt (E (L n) a).toReal)
  let W (n : ℕ) (a : Ω n) := physicalForcingOfSamplingPath (initializedPhysicalSamplingPath hT.le (L n) F hFc a)
  have hd (n : ℕ) : 0 ≤ d n := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hdlimit : Tendsto (fun n => (d n)^2) atTop (𝓝 0) := by
    have he (n : ℕ) : (d n)^2 = ((n:ℝ)+1)⁻¹ := by
      dsimp [d,L]
      rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg _),Nat.cast_add,Nat.cast_one]
    simp_rw [he]
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hLoc : nativeWidthVanishes law BLoc := by
    apply nativeWidthVanishes_of_fourthEnvelopes law (fun n => E (L n)) (fun n => hEm (L n))
      BLoc d (C:=3) (B:=A) hdlimit (fun n => hEI (L n))
    intro n
    exact ae_of_all _ fun a => by dsimp [BLoc]; nlinarith [hd n]
  have hV (n : ℕ) := hSize (L n)
  refine ⟨F,hFc,hF,?_⟩
  let U (n : ℕ) (a : Ω n) (t : Icc (0:ℝ) T) (r : Depth) :=
    nativeTrainingJointErrorAt hρ h hReg N m hT.le (W n a) (L n) a t r
  let I (n : ℕ) := Icc (0:ℝ) T × Fin ((L n).val+1)
  let J (_ : ℕ) := Icc (0:ℝ) T × Depth
  let E5 (n : ℕ) (a : Ω n) (i : I n) (j : Fin 5) :=
    nativeWeightedFiveErrorNorm m hT.le F hFc M S hC hD hCB hDB (L n) i.1 i.2 a j
  let UGrid (n : ℕ) (a : Ω n) (k : J n) := U n a k.1 k.2
  have hUniform' (j : Fin 5) (τ : ℝ) (hτ : 0 < τ) :
      Tendsto (fun n => law n {a | ∃ i, τ ≤ E5 n a i j}) atTop (𝓝 0) := by
    simpa only [I,E5,Prod.exists,law,L] using hUniform j τ hτ
  have hCore : ∀ e > (0:ℝ), ∃ τ > (0:ℝ), ∀ n,
      ∀ᵐ a ∂law n, BLoc n a < τ → (∀ i j, E5 n a i j < τ) → ∀ k, UGrid n a k < e := by
    intro e he
    let τ := e/(8*(1+C+D))
    have hτ : 0 < τ := by dsimp only [τ]; positivity
    refine ⟨τ,hτ,?_⟩
    intro n
    filter_upwards [hV n] with a hVa
    intro hb hw' k
    have hw (t : Icc (0:ℝ) T) (i : Fin ((L n).val+1)) (j : Fin 5) :
        nativeWeightedFiveErrorNorm m hT.le F hFc M S hC hD hCB hDB (L n) t i a j ≤ τ :=
      (hw' (t,i) j).le
    let P := 1+3*Real.sqrt (E (L n) a).toReal
    let D₀ := C*(τ+BLoc n a)
    have hP : 0 ≤ P := by dsimp [P]; positivity
    have hh := hCmp (L n) a τ P hτ.le hP hw hVa
    let g := nativeTrainingForwardError hρ h hReg N m hT.le (W n a) (L n) a
    let v := nativeTrainingAdjointError hρ h hReg N m hT.le (W n a) (L n) a
    let q := nativeTrainingParameterError hρ N m hT.le (W n a) (L n) a
    have hNorm (t : Icc (0:ℝ) T) :
        layerRMS (L n) (q t)+gridMaximum (L n).val (nativeGridErrorNorm (L n) g) t+
          gridMaximum (L n).val (nativeGridErrorNorm (L n) v) t ≤ D₀ := by
      have heq : (1+P)/Real.sqrt ((L n).val:ℝ) = BLoc n a := by
        dsimp [P,BLoc,d,div_eq_mul_inv]; ring
      rw [show D₀=C*(τ+BLoc n a) from rfl,← heq]
      exact hh t t.property
    let t := k.1
    let r := k.2
    have hdB : d n ≤ BLoc n a := by dsimp [BLoc]; nlinarith only [hd n,Real.sqrt_nonneg (E (L n) a).toReal]
    have heU : U n a t r ≤ 3*D₀+2*D*d n := by
      have hState := nativeTraining_nodeBound_of_grid hρ h hReg N m hT.le (W n a) (L n) a
        D₀ (D/Real.sqrt ((L n).val:ℝ)) hNorm (fun t => (hDpt (L n) a t).2) t r
      exact hState.trans_eq (by dsimp only [d,div_eq_mul_inv]; ring)
    have hsmall : 3*D₀+2*D*d n < e := by
      dsimp [D₀]
      have hAux : 3*(C*(τ+BLoc n a))+2*D*d n ≤ (6*C+2*D)*τ := by
        nlinarith only [mul_le_mul_of_nonneg_left hb.le hC₀.le,
          mul_le_mul_of_nonneg_left (hdB.trans hb.le) hD₀]
      refine hAux.trans_lt ?_
      dsimp [τ]
      have hDen : 0 < 8*(1+C+D) := by positivity
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ hDen).2
      nlinarith only [mul_nonneg hC₀.le he.le, mul_nonneg hD₀ he.le, he]
    exact heU.trans_lt hsmall
  intro e he
  simpa only [J,UGrid,U,W,law,L,Prod.exists] using
    nativeTraining_nodeLimit_of_sixEvents law BLoc E5 UGrid hLoc hUniform' hCore e he

end CompositionalNetwork.CLT
