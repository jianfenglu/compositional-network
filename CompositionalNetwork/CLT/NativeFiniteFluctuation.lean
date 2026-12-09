import CompositionalNetwork.CLT.NativeFluctuationCells
import CompositionalNetwork.TrainingVelocity

/-! Exact subtraction of finite-depth dynamics and their actual continuum
profiles: Appendix C.7, (210)–(213). -/
namespace CompositionalNetwork
open MeasureTheory Set
open scoped NNReal Interval

section Scaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem sqrtWidth_sq (L : ℕ+) : (Real.sqrt (L.val:ℝ))^2 = L.val :=
  Real.sq_sqrt (Nat.cast_nonneg _)

theorem sqrtWidth_ne_zero (L : ℕ+) : Real.sqrt (L.val:ℝ) ≠ 0 :=
  (Real.sqrt_pos.2 (Nat.cast_pos.mpr L.pos)).ne'

theorem sqrtWidth_mul_inv_width (L : ℕ+) :
    Real.sqrt (L.val:ℝ)*(L.val:ℝ)⁻¹ = (Real.sqrt (L.val:ℝ))⁻¹ := by
  let c := Real.sqrt (L.val:ℝ)
  have hc : c ≠ 0 := sqrtWidth_ne_zero L
  have hn : c*c = (L.val:ℝ) := by rw [← pow_two]; exact sqrtWidth_sq L
  change c*(L.val:ℝ)⁻¹ = c⁻¹
  calc
    _ = c*(c*c)⁻¹ := by rw [hn]
    _ = _ := by field_simp

/-- The scaled fluctuation changes no finite coordinate; reconstruct by
adding the inverse-square-root multiple to its continuum coordinate. -/
theorem fluctuation_reconstruct (L : ℕ+) (u v : E) :
    v + (Real.sqrt (L.val:ℝ))⁻¹ • (Real.sqrt (L.val:ℝ) • (u-v)) = u := by
  rw [smul_smul,inv_mul_cancel₀ (sqrtWidth_ne_zero L),one_smul]
  abel

end Scaling

variable {X Z Θ : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

/-- Raw grid version of the forward fluctuation in (48). -/
noncomputable def forwardGridFluctuation (L : ℕ+)
    (V : X →L[ℝ] Z) (φ : Z → Θ → Z) (θ : Fin L → Θ)
    (z : ℝ → X → Z) (i : Fin (L.val+1)) (x : X) : Z :=
  Real.sqrt (L.val:ℝ) • (forwardState L φ θ (V x) i-z (llnDepthGrid L i) x)

/-- Raw grid version of the adjoint fluctuation in (49). -/
noncomputable def adjointGridFluctuation (L : ℕ+)
    (V : X →L[ℝ] Z) (φ : Z → Θ → Z) (hφ : ∀ a, Differentiable ℝ (fun z => φ z a))
    (θ : Fin L → Θ) (p : ℝ → X → Z → Z) (i : Fin (L.val+1)) (x : X) (y : Z) : Z :=
  Real.sqrt (L.val:ℝ) • (networkAdjoint L φ hφ θ (V x) y i-p (llnDepthGrid L i) x y)

/-- Raw grid version of the parameter fluctuation in (50). -/
noncomputable def parameterGridFluctuation (L : ℕ+) (θ a : Fin L → Θ) (j : Fin L) : Θ :=
  Real.sqrt (L.val:ℝ) • (θ j-a j)

section Grid

variable {T : ℝ} {ρ : Measure (X × Z)} {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
variable {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
variable {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
variable {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
variable {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
variable (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
variable (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (L : ℕ+) (θ a : Fin L → Θ)

include hReg h ht in
/-- Equation (210), with the actual forward recurrence and continuum cell. -/
theorem forwardGridFluctuation_step (j : Fin L) (x : X) :
    let G := forwardGridFluctuation L V φ θ (z t)
    let Q := parameterGridFluctuation L θ a
    let c := Real.sqrt (L.val:ℝ)
    let u := z t (llnDepthGrid L j.castSucc) x + c⁻¹ • G j.castSucc x
    G j.succ x - G j.castSucc x =
      c⁻¹ • φ u (a j+c⁻¹ • Q j) -
        c • (∫ r in llnDepthGrid L j.castSucc..llnDepthGrid L j.succ,
          fluctuationForwardDrift φ (μ t) (z t) r x) := by
  dsimp only
  simp only [forwardGridFluctuation,parameterGridFluctuation,fluctuation_reconstruct]
  rw [← (h.fluctuationCellIntegrals hReg t ht x 0 L j).1,forwardState_succ]
  rw [← sqrtWidth_mul_inv_width,← smul_smul]
  rw [← smul_sub,← smul_sub]
  congr 1
  abel

include hReg h ht in
/-- Equation (211), with the actual outgoing adjoint at j.succ. -/
theorem adjointGridFluctuation_step
    (hφ : ∀ a, Differentiable ℝ (fun z => φ z a)) (j : Fin L) (x : X) (y : Z) :
    let G := forwardGridFluctuation L V φ θ (z t)
    let H := adjointGridFluctuation L V φ hφ θ (p t)
    let Q := parameterGridFluctuation L θ a
    let c := Real.sqrt (L.val:ℝ)
    let u := z t (llnDepthGrid L j.castSucc) x + c⁻¹ • G j.castSucc x
    let v := p t (llnDepthGrid L j.succ) x y + c⁻¹ • H j.succ x y
    H j.castSucc x y - H j.succ x y =
      c⁻¹ • (fderiv ℝ (fun w => φ w (a j+c⁻¹ • Q j)) u).adjoint v -
        c • (∫ r in llnDepthGrid L j.castSucc..llnDepthGrid L j.succ,
          fluctuationAdjointDrift φ (μ t) (z t) (p t) r x y) := by
  dsimp only
  simp only [adjointGridFluctuation,forwardGridFluctuation,parameterGridFluctuation,fluctuation_reconstruct]
  rw [← (h.fluctuationCellIntegrals hReg t ht x y L j).2,networkAdjoint_castSucc]
  simp only [map_add,map_smul,ContinuousLinearMap.adjoint_id,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.smul_apply]
  rw [← sqrtWidth_mul_inv_width,← smul_smul]
  rw [← smul_sub,← smul_sub]
  congr 1
  abel

include h ht in
omit [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] [IsProbabilityMeasure μ₀] in
/-- Forward part of (213), at the input. -/
theorem forwardGridFluctuation_zero (x : X) :
    forwardGridFluctuation L V φ θ (z t) 0 x = 0 := by
  rw [forwardGridFluctuation,llnDepthGrid_zero,(h.forward t ht).1 x,
    forwardState_zero,sub_self,smul_zero]

include h ht in
omit [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] [IsProbabilityMeasure μ₀] in
/-- The exact fluctuation terminal has the unchanged data residual; the
target cancels and leaves the forward fluctuation. -/
theorem adjointGridFluctuation_terminal (hφ : ∀ a, Differentiable ℝ (fun z => φ z a))
    (x : X) (y : Z) :
    adjointGridFluctuation L V φ hφ θ (p t) (Fin.last L) x y =
      forwardGridFluctuation L V φ θ (z t) (Fin.last L) x := by
  have hGrid : llnDepthGrid L (Fin.last L) = 1 := by
    change (L.val:ℝ)/(L.val:ℝ) = 1
    exact div_self (by exact_mod_cast L.property.ne')
  rw [adjointGridFluctuation,forwardGridFluctuation,hGrid,(h.adjoint t ht).1 x y,
    networkAdjoint_last,networkOutput, sub_sub_sub_cancel_right]

end Grid

section Training

variable [BorelSpace X] [SecondCountableTopology X] [BorelSpace Z] [SecondCountableTopology Z]
variable [ProperSpace Θ]

omit [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] in
/-- Equation (212). The finite training derivative uses the literal
outgoing p of the same layer; the continuum derivative is that of
the same input's auxiliary characteristic, evaluated at j.castSucc. -/
theorem parameterGridFluctuation_hasDerivWithinAt
    {T : ℝ} (ρ : Measure (X × Z)) [IsProbabilityMeasure ρ]
    (hρ : IsCompact ρ.support) (L : ℕ+) (V : X →L[ℝ] Z) (φ : Z → Θ → Z)
    (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (z : ℝ → ℝ → X → Z) (p : ℝ → ℝ → X → Z → Z)
    (θ a : ℝ → Fin L → Θ) (t : ℝ) (j : Fin L)
    (hθ : HasDerivWithinAt θ (layerVelocity ρ hρ L V φ hφ (θ t)) (Icc 0 T) t)
    (ha : HasDerivWithinAt (fun u => a u j)
      (continuumCoordinateVelocity ρ φ (z t) (p t) (layerDepth L j) (a t j)) (Icc 0 T) t) :
    let hDiff : ∀ a, Differentiable ℝ (fun z => φ z a) := fun a =>
      hφ.differentiable_one.comp (differentiable_id.prodMk (differentiable_const (c:=a)))
    let G := forwardGridFluctuation L V φ (θ t) (z t)
    let H := adjointGridFluctuation L V φ hDiff (θ t) (p t)
    let Q := parameterGridFluctuation L (θ t) (a t)
    let c := Real.sqrt (L.val:ℝ)
    HasDerivWithinAt (fun u => parameterGridFluctuation L (θ u) (a u) j)
      (c • (-(∫ xy, (fderiv ℝ (φ (z t (layerDepth L j) xy.1 +
          c⁻¹ • G j.castSucc xy.1)) (a t j+c⁻¹ • Q j)).adjoint
        (p t (llnDepthGrid L j.succ) xy.1 xy.2+c⁻¹ • H j.succ xy.1 xy.2) ∂ρ) -
        continuumCoordinateVelocity ρ φ (z t) (p t) (layerDepth L j) (a t j))) (Icc 0 T) t := by
  dsimp only
  have hGrid : llnDepthGrid L j.castSucc = (layerDepth L j:ℝ) := rfl
  simp_rw [← hGrid,forwardGridFluctuation,adjointGridFluctuation,parameterGridFluctuation]
  simp_rw [fluctuation_reconstruct]
  have h := (hasDerivWithinAt_layerVelocity_iff ρ hρ L V φ hφ θ (Icc 0 T) t).mp hθ j
  exact (h.sub ha).const_smul _

omit [CompleteSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] [ProperSpace Θ] in
/-- Parameter part of (213), for the actual matched initial labels. -/
theorem parameterGridFluctuation_initial {L : ℕ+} (θ a : ℝ → Fin L → Θ)
    (h0 : θ 0 = a 0) (j : Fin L) : parameterGridFluctuation L (θ 0) (a 0) j = 0 := by
  simp [parameterGridFluctuation,h0]

end Training

end CompositionalNetwork
