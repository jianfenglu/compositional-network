import CompositionalNetwork.CLT.NativeFiniteFluctuation
import CompositionalNetwork.ContinuumActualCharacteristic
import CompositionalNetwork.LLN.FiniteTrainingFamily

/-! Matched label construction for all depths in Appendix C.7.
Each finite output is trained by the actual ODE, and all widths use the
same continuum coordinate characteristic evaluated at their own labels. -/
namespace CompositionalNetwork
open MeasureTheory Set
open scoped NNReal

variable {X Z Θ : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] [ProperSpace Θ]

/-- A family of trained grids coupled to the real continuum solution by
literal equality of all input labels, not by a chosen later pairing. -/
structure NativeFluctuationFamily
    (T : ℝ) (ρ : Measure (X × Z)) [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    (V : X →L[ℝ] Z) (φ : Z → Θ → Z) (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (z : ℝ → ℝ → X → Z) (p : ℝ → ℝ → X → Z → Z) where
  trained (L : ℕ+) : ℝ → (Fin L → Θ) → (Fin L → Θ)
  aux : ℝ → Depth → Θ → Θ
  trained_init : ∀ L a, trained L 0 a = a
  aux_init : ∀ s a, aux 0 s a = a
  trained_ode : ∀ L a t, t ∈ Icc (0:ℝ) T →
    HasDerivWithinAt (fun u => trained L u a)
      (layerVelocity ρ hρ L V φ hφ (trained L t a)) (Icc 0 T) t
  aux_ode : ∀ s a t, t ∈ Icc (0:ℝ) T →
    HasDerivWithinAt (fun u => aux u s a)
      (continuumCoordinateVelocity ρ φ (z t) (p t) s (aux t s a)) (Icc 0 T) t
  trained_continuous : ∀ L : ℕ+, Continuous (fun ta : Icc (0:ℝ) T × (Fin L → Θ) => trained L ta.1 ta.2)
  aux_continuous : Continuous (fun tsa : Icc (0:ℝ) T × Depth × Θ => aux tsa.1 tsa.2.1 tsa.2.2)

/-- The genuine family exists under the actual compact-data regularity,
without any bounded assumption on the independently drawn labels. -/
theorem exists_nativeFluctuationFamily
    {T : ℝ} (hT : 0 ≤ T) {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ]
    (hρ : IsCompact ρ.support) {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p) :
    Nonempty (NativeFluctuationFamily T ρ hρ V φ (hReg.smooth.of_le (by decide)) z p) := by
  choose f h₀ hODE hC using fun L : ℕ+ => finite_training_family_on ρ hρ L V φ hReg.smooth
    K.coe_nonneg hReg.zero hReg.state_bound hReg.parameter_bound hT
  obtain ⟨_,_,G,_,_,hG₀,hGODE,_,_,hGC,_⟩ := h.actual_coordinateCharacteristic hT hρ K hReg
  exact ⟨⟨f,G,h₀,hG₀,hODE,hGODE,hC,hGC⟩⟩

variable {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] {hρ : IsCompact ρ.support}
variable {V : X →L[ℝ] Z} {φ : Z → Θ → Z} {hφ : ContDiff ℝ 1 (Function.uncurry φ)}
variable {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}

/-- The original same-sample auxiliary layer vector. -/
noncomputable def NativeFluctuationFamily.auxVector
    (F : NativeFluctuationFamily T ρ hρ V φ hφ z p) (L : ℕ+) (t : ℝ) (a : Fin L → Θ) (j : Fin L) : Θ :=
  F.aux t (layerDepth L j) (a j)

omit [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] in
theorem NativeFluctuationFamily.parameterGridFluctuation_initial
    (F : NativeFluctuationFamily T ρ hρ V φ hφ z p) (L : ℕ+) (a : Fin L → Θ) (j : Fin L) :
    parameterGridFluctuation L (F.trained L 0 a) (F.auxVector L 0 a) j = 0 := by
  apply CompositionalNetwork.parameterGridFluctuation_initial (fun t => F.trained L t a)
    (fun t => F.auxVector L t a) _ j
  ext i
  change F.trained L 0 a i = F.auxVector L 0 a i
  rw [F.trained_init]
  exact (F.aux_init (layerDepth L i) (a i)).symm

omit [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] in
/-- Apply the exact parameter fluctuation equation to the literal
trained and auxiliary families, under arbitrary initial main labels. -/
theorem NativeFluctuationFamily.parameterEquation
    (F : NativeFluctuationFamily T ρ hρ V φ hφ z p) (L : ℕ+) (a : Fin L → Θ)
    (j : Fin L) (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
    HasDerivWithinAt (fun u => parameterGridFluctuation L (F.trained L u a) (F.auxVector L u a) j)
      (Real.sqrt (L.val:ℝ) •
        (layerVelocity ρ hρ L V φ hφ (F.trained L t a) j -
          continuumCoordinateVelocity ρ φ (z t) (p t) (layerDepth L j) (F.auxVector L t a j)))
      (Icc 0 T) t := by
  unfold parameterGridFluctuation
  have hf := (hasDerivWithinAt_pi.1 (F.trained_ode L a t ht)) j
  exact (hf.sub (F.aux_ode (layerDepth L j) (a j) t ht)).const_smul _

end CompositionalNetwork
