import CompositionalNetwork.CLT.NativeFiniteFluctuation
import CompositionalNetwork.CLT.SamplingGridForcing
import CompositionalNetwork.CLT.FluctuationAccumulatedGronwall

/-! The exact forward fluctuation has the deterministic stability bound
(220) once the averaged drift's cell quadrature is bounded. -/
namespace CompositionalNetwork
open MeasureTheory Set
open scoped NNReal Interval

variable {X Z Θ : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] [MeasurableSpace Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
variable [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

/-- The raw grid forcing uses the actual auxiliary layer at the same label
and the actual averaged continuum field; it accumulates the (35) terms. -/
noncomputable def forwardRawGridNoise
    (L : ℕ+) (φ : Z → Θ → Z) (μ : Measure (ParameterPath Θ)) (z : ℝ → X → Z)
    (a : Fin L → Θ) (i : Fin (L.val+1)) (x : X) : Z :=
  finiteSamplingField L (fun (_ : Unit) j θ => φ (z (layerDepth L j) x) θ -
    averagedResidual φ μ (layerDepth L j) (z (layerDepth L j) x))
    (fun j (_ : Unit) => a j) () (llnDepthGrid L i) ()

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [CompleteSpace Z] [MeasurableSpace Z] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] in
theorem forwardRawGridNoise_zero
    (L : ℕ+) (φ : Z → Θ → Z) (μ : Measure (ParameterPath Θ)) (z : ℝ → X → Z)
    (a : Fin L → Θ) (x : X) :
    forwardRawGridNoise L φ μ z a 0 x = 0 := by
  have hw (i : Fin L) : forcingWeight L i 0 = 0 :=
    forcingWeight_eq_zero_of_le L i (llnDepthGrid_mem_unitInterval L i.castSucc).1
  simp [forwardRawGridNoise,finiteSamplingField,hw]

/-- A convenient named form of the exact scaled quadrature defect. -/
noncomputable def forwardRawGridDefect
    (L : ℕ+) (φ : Z → Θ → Z) (μ : Measure (ParameterPath Θ))
    (z : ℝ → X → Z) (j : Fin L) (x : X) : Z :=
  (Real.sqrt (L.val:ℝ))⁻¹ • averagedResidual φ μ (layerDepth L j) (z (layerDepth L j) x) -
    Real.sqrt (L.val:ℝ) •
      (∫ r in llnDepthGrid L j.castSucc..llnDepthGrid L j.succ,
        fluctuationForwardDrift φ μ z r x)

/-- Forward part of deterministic C.9 with a pointwise raw forcing
envelope; after integrating over the data it implies the L⁴ bound.
The only input not yet derived here is the depth cell quadrature bound. -/
theorem forwardGridFluctuation_bound_of_forcing
    {T : ℝ} {ρ : Measure (X × Z)} {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (L : ℕ+) (θ a : Fin L → Θ) (x : X)
    {W Q D : ℝ} (hW : 0 ≤ W) (hQ : 0 ≤ Q) (hD : 0 ≤ D)
    (hw : ∀ i, ‖forwardRawGridNoise L φ (μ t) (z t) a i x‖ ≤ W)
    (hq : ∀ j, ‖parameterGridFluctuation L θ a j‖ ≤ Q)
    (hd : ∀ j, ‖forwardRawGridDefect L φ (μ t) (z t) j x‖ ≤ (L.val:ℝ)⁻¹*D) :
    ∀ i, ‖forwardGridFluctuation L V φ θ (z t) i x‖ ≤
      W + Real.exp ((K:ℝ)+1)*((K:ℝ)*W+(K:ℝ)*Q+D) := by
  let G (i : Fin (L.val+1)) := forwardGridFluctuation L V φ θ (z t) i x
  let w (i : Fin (L.val+1)) := forwardRawGridNoise L φ (μ t) (z t) a i x
  have hG0 : G 0 = 0 := forwardGridFluctuation_zero h t ht L θ x
  have hw0 : w 0 = 0 := forwardRawGridNoise_zero L φ (μ t) (z t) a x
  have hd₀ (j : Fin L) :
      ‖(G j.succ-w j.succ)-(G j.castSucc-w j.castSucc)‖ ≤
        (L.val:ℝ)⁻¹*((K:ℝ)*‖G j.castSucc‖+((K:ℝ)*Q + D)) := by
    let c := Real.sqrt (L.val:ℝ)
    let Zj := z t (layerDepth L j) x
    let Qj := parameterGridFluctuation L θ a j
    let Nj := forwardRawGridDefect L φ (μ t) (z t) j x
    let Dφ := φ (Zj+c⁻¹ • G j.castSucc) (a j+c⁻¹ • Qj)-φ Zj (a j)
    have hstep : G j.succ-G j.castSucc =
        c⁻¹ • φ (Zj+c⁻¹ • G j.castSucc) (a j+c⁻¹ • Qj) -
        c • (∫ r in llnDepthGrid L j.castSucc..llnDepthGrid L j.succ,
          fluctuationForwardDrift φ (μ t) (z t) r x) :=
      forwardGridFluctuation_step hReg h t ht L θ a j x
    have hwstep : w j.succ-w j.castSucc =
        c⁻¹ • (φ Zj (a j)-averagedResidual φ (μ t) (layerDepth L j) Zj) :=
      finiteSamplingField_grid_sub _ _ _ _ _ _
    have hEq : (G j.succ-w j.succ)-(G j.castSucc-w j.castSucc) = c⁻¹ • Dφ+Nj := by
      rw [show (G j.succ-w j.succ)-(G j.castSucc-w j.castSucc) =
        (G j.succ-G j.castSucc)-(w j.succ-w j.castSucc) by abel,hstep,hwstep]
      simp only [Dφ,Nj,forwardRawGridDefect,c,smul_sub]
      abel
    have hc : 0 ≤ c⁻¹ := by dsimp [c]; positivity
    have hu : ‖Dφ‖ ≤ (K:ℝ)*(c⁻¹*(‖G j.castSucc‖+‖Qj‖)) := by
      calc
        _ ≤ ‖φ (Zj+c⁻¹ • G j.castSucc) (a j+c⁻¹ • Qj)-φ Zj (a j+c⁻¹ • Qj)‖ +
            ‖φ Zj (a j+c⁻¹ • Qj)-φ Zj (a j)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (K:ℝ)*‖(Zj+c⁻¹ • G j.castSucc)-Zj‖ +
            (K:ℝ)*‖(a j+c⁻¹ • Qj)-a j‖ :=
          add_le_add ((hReg.state_lipschitz _).norm_sub_le _ _)
            ((hReg.parameter_lipschitz _).norm_sub_le _ _)
        _ = _ := by rw [add_sub_cancel_left,add_sub_cancel_left,norm_smul,norm_smul,
          Real.norm_eq_abs,abs_of_nonneg hc]; ring
    have hc2 : (c⁻¹)^2 = (L.val:ℝ)⁻¹ := by rw [inv_pow]; exact congrArg Inv.inv (sqrtWidth_sq L)
    rw [hEq]
    calc
      _ ≤ ‖c⁻¹ • Dφ‖+‖Nj‖ := norm_add_le _ _
      _ ≤ c⁻¹*((K:ℝ)*(c⁻¹*(‖G j.castSucc‖+‖Qj‖))) + (L.val:ℝ)⁻¹*D := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
        exact add_le_add (mul_le_mul_of_nonneg_left hu hc) (hd j)
      _ = (L.val:ℝ)⁻¹*((K:ℝ)*(‖G j.castSucc‖+‖Qj‖)+D) := by rw [← hc2]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hj := mul_le_mul_of_nonneg_left (hq j) K.coe_nonneg
        change (K:ℝ)*‖Qj‖ ≤ (K:ℝ)*Q at hj
        linarith only [hj]
  intro i
  have hb := gridFluctuation_bound_of_accumulated_forward L G w K.coe_nonneg
    (B:=(K:ℝ)*Q+D) (by positivity) hW hw hd₀ i
  simpa only [G,hG0,hw0,sub_self,norm_zero,zero_add,add_assoc] using hb

end CompositionalNetwork
