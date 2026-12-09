import CompositionalNetwork.CLT.NativeTrainingLemma44Nodes
import CompositionalNetwork.CLT.WeightedSupremumBridge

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

noncomputable def nativeTrainingJointErrorSup
    (hT : 0 ≤ T) (w : PhysicalForcing T ρ) (L : ℕ+) (a : Fin L → Θ) : ℝ≥0∞ :=
  ⨆ (t : Icc (0:ℝ) T) (r : Depth), ENNReal.ofReal
    (‖nativeTrainingForwardPath hρ h hReg N L a (t,r)-((m.coeff.solve hT w).1 t).1 r‖+
     ‖nativeTrainingAdjointPath hρ h hReg N L a (t,r)-((m.coeff.solve hT w).1 t).2 r‖+
     layerRMS L (nativeTrainingParameterError hρ N m hT w L a t))

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 3500000 in
theorem nativeTraining_lemma44 (hT : 0 < T) (hMom : InitialPathMoment μ₀)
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
          independentInitializationLaw L μ₀ {a |
            ENNReal.ofReal ε ≤ nativeTrainingJointErrorSup hρ h hReg N m hT.le
              (physicalForcingOfSamplingPath (initializedPhysicalSamplingPath hT.le L F hFc a)) L a})
          atTop (𝓝 0)) := by
  obtain ⟨F,hFc,hF,hNode⟩ := nativeTraining_lemma44_nodeLimit hρ h hReg N m
    hT hMom K₃ h₃ hK₃ hZZ hZΘ hΘΘ
  refine ⟨F,hFc,hF,?_⟩
  intro ε hε
  let L (n : ℕ) : ℕ+ := ⟨n+1,Nat.succ_pos _⟩
  let Ω (n : ℕ) := Fin (L n) → Θ
  let law (n : ℕ) : Measure (Ω n) := independentInitializationLaw (L n) μ₀
  let U (n : ℕ) (a : Ω n) (t : Icc (0:ℝ) T) (r : Depth) :=
    nativeTrainingJointErrorAt hρ h hReg N m hT.le
      (physicalForcingOfSamplingPath (initializedPhysicalSamplingPath hT.le (L n) F hFc a)) (L n) a t r
  have hNode' : ∀ e > (0:ℝ), Tendsto (fun n => law n {a | ∃ t r, e ≤ U n a t r}) atTop (𝓝 0) :=
    hNode
  have hLimit := tendsto_weightedSupremum_meas_of_nodeEvents
    (Ω := Ω) (I := fun _ => Depth) (τ := Icc (0:ℝ) T) law U hNode' hε
  exact hLimit

end CompositionalNetwork.CLT
