import CompositionalNetwork.CLT.FluctuationForwardStability
import CompositionalNetwork.CLT.FluctuationAccumulatedGronwallBackward

/-! The adjoint stability bound (222), for the original outgoing-adjoint
equation and its accumulated same-label suffix noise. -/
namespace CompositionalNetwork
open MeasureTheory Set
open scoped NNReal Interval

variable {X Z Θ : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] [MeasurableSpace Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
variable [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

/-- Accumulate the literal adjoint raw sampling profile of (36). -/
noncomputable def adjointRawGridNoise
    (L : ℕ+) (φ : Z → Θ → Z) (μ : Measure (ParameterPath Θ)) (z : ℝ → X → Z)
    (p : ℝ → X → Z → Z) (a : Fin L → Θ) (i : Fin (L.val+1)) (x : X) (y : Z) : Z :=
  finiteSamplingField L (fun (_ : Unit) j θ =>
    (continuumStatePartial φ (z (layerDepth L j) x) θ -
      averagedStateJacobian φ μ (layerDepth L j) (z (layerDepth L j) x)).adjoint
      (p (layerDepth L j) x y))
    (fun j (_ : Unit) => a j) () (llnDepthGrid L i) ()

/-- The scaled adjoint quadrature error against the exact forward ODE fields. -/
noncomputable def adjointRawGridDefect
    (L : ℕ+) (φ : Z → Θ → Z) (μ : Measure (ParameterPath Θ))
    (z : ℝ → X → Z) (p : ℝ → X → Z → Z) (j : Fin L) (x : X) (y : Z) : Z :=
  (Real.sqrt (L.val:ℝ))⁻¹ •
    (averagedStateJacobian φ μ (layerDepth L j) (z (layerDepth L j) x)).adjoint
      (p (layerDepth L j) x y) -
    Real.sqrt (L.val:ℝ) •
      (∫ r in llnDepthGrid L j.castSucc..llnDepthGrid L j.succ,
        fluctuationAdjointDrift φ μ z p r x y)

/-- The outgoing adjoint error is controlled by the accumulated suffix
conditional on the deterministic cell and continuum depth-profile bounds. -/
theorem adjointGridFluctuation_bound_of_forcing
    {T : ℝ} {ρ : Measure (X × Z)} {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (L : ℕ+) (θ a : Fin L → Θ)
    (hφ : ∀ a, Differentiable ℝ (fun z => φ z a)) (x : X) (y : Z)
    {W Q D DP P R : ℝ}
    (hW : 0 ≤ W) (hQ : 0 ≤ Q) (hD : 0 ≤ D) (hDP : 0 ≤ DP) (hP : 0 ≤ P) (hR : 0 ≤ R)
    (hw : ∀ i, ‖adjointRawGridNoise L φ (μ t) (z t) (p t) a i x y‖ ≤ W)
    (hq : ∀ j, ‖parameterGridFluctuation L θ a j‖ ≤ Q)
    (hg : ∀ i, ‖forwardGridFluctuation L V φ θ (z t) i x‖ ≤ R)
    (hp : ∀ i, ‖p t (llnDepthGrid L i) x y‖ ≤ P)
    (hpΔ : ∀ j : Fin L, ‖p t (llnDepthGrid L j.succ) x y -
      p t (llnDepthGrid L j.castSucc) x y‖ ≤ (L.val:ℝ)⁻¹*DP)
    (hd : ∀ j, ‖adjointRawGridDefect L φ (μ t) (z t) (p t) j x y‖ ≤ (L.val:ℝ)⁻¹*D) :
    ∀ i, ‖adjointGridFluctuation L V φ hφ θ (p t) i x y‖ ≤
      2*W + Real.exp ((K:ℝ)+1)*(R+(K:ℝ)*(2*W)+(K:ℝ)*P*(R+Q)+(K:ℝ)*DP+D) := by
  let G (i : Fin (L.val+1)) := forwardGridFluctuation L V φ θ (z t) i x
  let H (i : Fin (L.val+1)) := adjointGridFluctuation L V φ hφ θ (p t) i x y
  let v (i : Fin (L.val+1)) := adjointRawGridNoise L φ (μ t) (z t) (p t) a i x y
  let w (i : Fin (L.val+1)) := v (Fin.last L)-v i
  have hw' (i) : ‖w i‖ ≤ 2*W := (norm_sub_le _ _).trans (by linarith only [hw i,hw (Fin.last L)])
  have hHT : ‖H (Fin.last L)-w (Fin.last L)‖ ≤ R := by
    have hEq : H (Fin.last L) = G (Fin.last L) := adjointGridFluctuation_terminal h t ht L θ hφ x y
    simp only [w,sub_self,sub_zero,hEq]
    exact hg _
  let c := Real.sqrt (L.val:ℝ)
  let δ := (L.val:ℝ)⁻¹
  have hc : 0 ≤ c⁻¹ := by dsimp [c]; positivity
  have hc1 : c⁻¹ ≤ 1 := by
    have h : 1 ≤ (L.val:ℝ) := by exact_mod_cast L.pos
    apply (inv_le_one₀ (Real.sqrt_pos.2 (Nat.cast_pos.mpr L.pos))).2
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h
  have hc2 : (c⁻¹)^2 = δ := by rw [inv_pow]; exact congrArg Inv.inv (sqrtWidth_sq L)
  have hstep (j : Fin L) :
      ‖(H j.castSucc-w j.castSucc)-(H j.succ-w j.succ)‖ ≤
        δ*((K:ℝ)*‖H j.succ‖+((K:ℝ)*P*(R+Q)+(K:ℝ)*DP+D)) := by
    let Zj := z t (layerDepth L j) x
    let Pj := p t (llnDepthGrid L j.castSucc) x y
    let Pj' := p t (llnDepthGrid L j.succ) x y
    let Qj := parameterGridFluctuation L θ a j
    let J := continuumStatePartial φ Zj (a j)
    let J' := continuumStatePartial φ (Zj+c⁻¹ • G j.castSucc) (a j+c⁻¹ • Qj)
    let Nj := adjointRawGridDefect L φ (μ t) (z t) (p t) j x y
    let A := averagedStateJacobian φ (μ t) (layerDepth L j) Zj
    have hH : H j.castSucc-H j.succ =
        c⁻¹ • J'.adjoint (Pj'+c⁻¹ • H j.succ) -
        c • (∫ r in llnDepthGrid L j.castSucc..llnDepthGrid L j.succ,
          fluctuationAdjointDrift φ (μ t) (z t) (p t) r x y) :=
      adjointGridFluctuation_step hReg h t ht L θ a hφ j x y
    have hv : v j.succ-v j.castSucc = c⁻¹ • (J-A).adjoint Pj :=
      finiteSamplingField_grid_sub _ _ _ _ _ _
    have hEq : (H j.castSucc-w j.castSucc)-(H j.succ-w j.succ) =
        c⁻¹ • (J'.adjoint (Pj'+c⁻¹ • H j.succ)-J.adjoint Pj)+Nj := by
      rw [show (H j.castSucc-w j.castSucc)-(H j.succ-w j.succ) =
        (H j.castSucc-H j.succ)-(v j.succ-v j.castSucc) by dsimp [w]; abel,hH,hv]
      simp only [Nj,adjointRawGridDefect,A,Pj,c,smul_sub,map_sub,ContinuousLinearMap.sub_apply]
      abel
    have hJ : ‖J‖ ≤ (K:ℝ) := hReg.state_bound _ _
    have hJ' : ‖J'‖ ≤ (K:ℝ) := hReg.state_bound _ _
    have hΔJ : ‖J'-J‖ ≤ (K:ℝ)*(c⁻¹*(R+Q)) := by
      let Jₘ := continuumStatePartial φ Zj (a j+c⁻¹ • Qj)
      have h₁ : ‖J'-Jₘ‖ ≤ (K:ℝ)*(c⁻¹*‖G j.castSucc‖) := by
        have hh := (hReg.statePartial_state_lipschitz (a j+c⁻¹ • Qj)).norm_sub_le
          (Zj+c⁻¹ • G j.castSucc) Zj
        simpa only [J',Jₘ,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc] using hh
      have h₂ : ‖Jₘ-J‖ ≤ (K:ℝ)*(c⁻¹*‖Qj‖) := by
        have hh := (hReg.statePartial_parameter_lipschitz Zj).norm_sub_le (a j+c⁻¹ • Qj) (a j)
        simpa only [Jₘ,J,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc] using hh
      exact ((norm_sub_le_norm_sub_add_norm_sub J' Jₘ J).trans
        (add_le_add h₁ h₂)).trans (by
          have hGq : ‖G j.castSucc‖+‖Qj‖ ≤ R+Q := add_le_add (hg _) (hq _)
          have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGq hc) K.coe_nonneg
          nlinarith only [h])
    have hR1 : ‖J'.adjoint (c⁻¹ • H j.succ)‖ ≤
        (K:ℝ)*(c⁻¹*‖H j.succ‖) := by
      apply (J'.adjoint.le_opNorm _).trans
      rw [ContinuousLinearMap.adjoint.norm_map,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_right hJ' (by positivity)
    have hR2 : ‖(J'-J).adjoint Pj'‖ ≤ (K:ℝ)*(c⁻¹*(R+Q))*P := by
      apply ((J'-J).adjoint.le_opNorm _).trans
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul hΔJ (hp _) (norm_nonneg _) (by positivity)
    have hR3 : ‖J.adjoint (Pj'-Pj)‖ ≤ (K:ℝ)*(δ*DP) := by
      apply (J.adjoint.le_opNorm _).trans
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul hJ (hpΔ j) (norm_nonneg _) K.coe_nonneg
    have hAlgebra : J'.adjoint (Pj'+c⁻¹ • H j.succ)-J.adjoint Pj =
        J'.adjoint (c⁻¹ • H j.succ)+(J'-J).adjoint Pj'+J.adjoint (Pj'-Pj) := by
      simp only [map_add,map_sub,ContinuousLinearMap.sub_apply]
      abel
    rw [hEq,hAlgebra]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
    have hB := (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add hR1 hR2)) hR3)
    apply (add_le_add (mul_le_mul_of_nonneg_left hB hc) (hd j)).trans
    have hdp : c⁻¹*((K:ℝ)*(δ*DP)) ≤ (K:ℝ)*(δ*DP) :=
      mul_le_of_le_one_left (by dsimp [δ]; positivity) hc1
    have hRec (r : ℝ) : c⁻¹*((K:ℝ)*(c⁻¹*r)) = δ*((K:ℝ)*r) := by rw [← hc2]; ring
    have hRec' : c⁻¹*((K:ℝ)*(c⁻¹*(R+Q))*P) = δ*((K:ℝ)*P*(R+Q)) := by rw [← hc2]; ring
    rw [mul_add,mul_add,hRec,hRec']
    calc
      _ ≤ δ*((K:ℝ)*‖H j.succ‖)+δ*((K:ℝ)*P*(R+Q))+
          (K:ℝ)*(δ*DP)+δ*D := add_le_add (add_le_add le_rfl hdp) le_rfl
      _ = _ := by ring
  have hh := gridFluctuation_bound_of_accumulated_backward L H w K.coe_nonneg
    (B:=(K:ℝ)*P*(R+Q)+(K:ℝ)*DP+D) (by positivity) (by positivity : 0 ≤ 2*W)
    hw' hstep
  intro i
  exact (hh i).trans (by
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    linarith only [hHT])

end CompositionalNetwork
