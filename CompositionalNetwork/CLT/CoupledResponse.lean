module

public import CompositionalNetwork.CLT.DepthBackward
public import CompositionalNetwork.CLT.PathOperator
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Deterministic elimination in the coupled linear fluctuation system

The two parameter-to-state coefficients have the **whole depth-integrated**
type, not a fixed-section evaluation on L². This is the interface for the
coefficient estimates of Appendix C.3 and C.5. The response construction
works on the full continuous Hilbert path space.
-/

public section

namespace CompositionalNetwork.CLT

open Set MeasureTheory

variable {Z P Q : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable {T : ℝ}

/-- Product of the forward and adjoint depth profiles. -/
abbrev ResponseStates (Z P : Type*) [TopologicalSpace Z] [TopologicalSpace P] :=
  DepthResponse Z × DepthResponse P

/-- Coefficients of (47) in their integrated types. `B` and `D` are suffix
integrals; `C` is a prefix integral. `J` is the terminal state lift. -/
structure CoupledResponseCoefficients (T : ℝ) (Z P Q : Type*)
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] where
  A : ResponsePath T (DepthResponse (Z →L[ℝ] Z))
  Aadj : ResponsePath T (DepthResponse (P →L[ℝ] P))
  J : Z →L[ℝ] P
  B : ResponsePath T (DepthResponse Z →L[ℝ] DepthResponse P)
  C : ResponsePath T (Q →L[ℝ] DepthResponse Z)
  D : ResponsePath T (Q →L[ℝ] DepthResponse P)
  M : ResponsePath T (Q →L[ℝ] Q)
  F : ResponsePath T (ResponseStates Z P →L[ℝ] Q)

namespace CoupledResponseCoefficients

variable (c : CoupledResponseCoefficients T Z P Q)

private noncomputable def liftTerminal : DepthResponse Z →L[ℝ] DepthResponse P :=
  (ContinuousLinearMap.const ℝ ResponseDepth).comp
    (c.J.comp (ContinuousMap.evalCLM (R := ℝ) responseDepthOne))

private noncomputable def adjointForcingDifference : DepthResponse P →L[ℝ] DepthResponse P :=
  ((ContinuousLinearMap.const ℝ ResponseDepth).comp
    (ContinuousMap.evalCLM (R := ℝ) responseDepthOne)) - ContinuousLinearMap.id ℝ _

private noncomputable def fromForwardForcing : ResponseStates Z P × Q →L[ℝ] DepthResponse Z :=
  (ContinuousLinearMap.fst ℝ (DepthResponse Z) (DepthResponse P)).comp
    (ContinuousLinearMap.fst ℝ (ResponseStates Z P) Q)

private noncomputable def fromAdjointForcing : ResponseStates Z P × Q →L[ℝ] DepthResponse P :=
  (ContinuousLinearMap.snd ℝ (DepthResponse Z) (DepthResponse P)).comp
    (ContinuousLinearMap.fst ℝ (ResponseStates Z P) Q)

variable [CompleteSpace Z] [CompleteSpace P]

/-- Solve the first depth equation at specified physical time and `Q`. -/
private noncomputable def forwardAt :
    ResponsePath T ((ResponseStates Z P × Q) →L[ℝ] DepthResponse Z) :=
  ⟨fun t => (linearResponse zero_le_one (c.A t)).comp
      (fromForwardForcing + (c.C t).comp (ContinuousLinearMap.snd ℝ _ _)),
   (continuous_linearResponse zero_le_one c.A).clm_comp
       (continuous_const.add (c.C.continuous.clm_comp continuous_const))⟩

/-- Solve the second depth equation, with the exact terminal lift and suffix orientation. -/
private noncomputable def adjointAt :
    ResponsePath T ((ResponseStates Z P × Q) →L[ℝ] DepthResponse P) :=
  ⟨fun t => (backwardResponse (c.Aadj t)).comp
    (((liftTerminal c + c.B t).comp (forwardAt c t)) +
      (adjointForcingDifference.comp fromAdjointForcing +
        (c.D t).comp (ContinuousLinearMap.snd ℝ _ _))),
   (continuous_backwardResponse c.Aadj).clm_comp
     (((continuous_const.add c.B.continuous).clm_comp (forwardAt c).continuous).add
       (continuous_const.add (c.D.continuous.clm_comp continuous_const)))⟩

private noncomputable def statesAt :
    ResponsePath T ((ResponseStates Z P × Q) →L[ℝ] ResponseStates Z P) :=
  ⟨fun t => (ContinuousLinearMap.inl ℝ _ _).comp (forwardAt c t) +
      (ContinuousLinearMap.inr ℝ _ _).comp (adjointAt c t),
    (continuous_const.clm_comp (forwardAt c).continuous).add
      (continuous_const.clm_comp (adjointAt c).continuous)⟩

private noncomputable def updateAt :
    ResponsePath T ((ResponseStates Z P × Q) →L[ℝ] Q) :=
  ⟨fun t => (c.M t).comp (ContinuousLinearMap.snd ℝ _ _) + (c.F t).comp (statesAt c t),
    (c.M.continuous.clm_comp continuous_const).add (c.F.continuous.clm_comp (statesAt c).continuous)⟩

private noncomputable def forcingUpdate : ResponsePath T (ResponseStates Z P →L[ℝ] Q) :=
  ⟨fun t => (updateAt c t).comp (ContinuousLinearMap.inl ℝ _ _),
    (updateAt c).continuous.clm_comp continuous_const⟩

private noncomputable def internalUpdate : ResponsePath T (Q →L[ℝ] Q) :=
  ⟨fun t => (updateAt c t).comp (ContinuousLinearMap.inr ℝ _ _),
    (updateAt c).continuous.clm_comp continuous_const⟩

private theorem updateAt_split (t : Icc (0 : ℝ) T) (v : ResponseStates Z P) (q : Q) :
    updateAt c t (v, q) = forcingUpdate c t v + internalUpdate c t q := by
  have h : (v,q) = ContinuousLinearMap.inl ℝ _ _ v +
      ContinuousLinearMap.inr ℝ _ _ q := by simp
  conv_lhs => rw [h, map_add]
  rfl

variable [CompleteSpace Q]

/-- Full parameter solution of the last integral equation, after eliminating the two depth states. -/
noncomputable def parameterResponse (hT : 0 ≤ T) :
    ResponsePath T (ResponseStates Z P) →L[ℝ] ResponsePath T Q :=
  (linearResponse hT (internalUpdate c)).comp
      ((responsePrimitive hT).comp (pathOperator (forcingUpdate c)))

private noncomputable def joinInput (hT : 0 ≤ T) :
    ResponsePath T (ResponseStates Z P) →L[ℝ] ResponsePath T (ResponseStates Z P × Q) :=
  pathOperator (.const _ (ContinuousLinearMap.inl ℝ _ _)) +
    (pathOperator (.const _ (ContinuousLinearMap.inr ℝ _ _))).comp (parameterResponse c hT)

private theorem joinInput_apply (hT : 0 ≤ T) (w : ResponsePath T (ResponseStates Z P))
    (t : Icc (0 : ℝ) T) : joinInput c hT w t = (w t, parameterResponse c hT w t) := by
  simp [joinInput]

/-- Actual forward and adjoint paths recovered from the full parameter solution. -/
noncomputable def stateResponse (hT : 0 ≤ T) :
    ResponsePath T (ResponseStates Z P) →L[ℝ] ResponsePath T (ResponseStates Z P) :=
  (pathOperator (statesAt c)).comp (joinInput c hT)

/-- The full output map is continuous linear in the original Z/P forcing. -/
noncomputable def solve (hT : 0 ≤ T) :
    ResponsePath T (ResponseStates Z P) →L[ℝ]
      (ResponsePath T (ResponseStates Z P) × ResponsePath T Q) :=
  (stateResponse c hT).prod (parameterResponse c hT)

/-- Integrated equations (47a–c), with no choice of a section for the L²-valued parameter input. -/
def IsSolution (hT : 0 ≤ T) (w : ResponsePath T (ResponseStates Z P))
    (Y : ResponsePath T (ResponseStates Z P) × ResponsePath T Q) : Prop :=
  (∀ t, (Y.1 t).1 = (w t).1 + c.C t (Y.2 t) +
    volterraIntegral zero_le_one (c.A t) (Y.1 t).1) ∧
  (∀ t, (Y.1 t).2 = liftTerminal c (Y.1 t).1 + adjointForcingDifference (w t).2 +
    c.B t (Y.1 t).1 + c.D t (Y.2 t) + backwardVolterraIntegral (c.Aadj t) (Y.1 t).2) ∧
  (∀ t, Y.2 t = ∫ r in 0..(t : ℝ),
    c.M (continuumTimeClamp hT r) (Y.2 (continuumTimeClamp hT r)) +
      c.F (continuumTimeClamp hT r) (Y.1 (continuumTimeClamp hT r)))

omit [CompleteSpace Q] in
private theorem statesAt_apply (t : Icc (0 : ℝ) T) (v : ResponseStates Z P) (q : Q) :
    statesAt c t (v, q) = (forwardAt c t (v, q), adjointAt c t (v, q)) := by
  simp [statesAt]

omit [CompleteSpace P] [CompleteSpace Q] in
private theorem forwardAt_apply (t : Icc (0 : ℝ) T) (v : ResponseStates Z P) (q : Q) :
    forwardAt c t (v, q) = linearResponse zero_le_one (c.A t) (v.1 + c.C t q) := by
  rfl

omit [CompleteSpace Q] in
private theorem adjointAt_apply (t : Icc (0 : ℝ) T) (v : ResponseStates Z P) (q : Q) :
    adjointAt c t (v, q) = backwardResponse (c.Aadj t)
      (liftTerminal c (forwardAt c t (v, q)) + adjointForcingDifference v.2 +
        c.B t (forwardAt c t (v, q)) + c.D t q) := by
  change backwardResponse (c.Aadj t)
    ((liftTerminal c (forwardAt c t (v, q)) + c.B t (forwardAt c t (v, q))) +
       (adjointForcingDifference v.2 + c.D t q)) = _
  congr 1
  abel

private theorem parameterResponse_eq (hT : 0 ≤ T) (w : ResponsePath T (ResponseStates Z P)) :
    parameterResponse c hT w = responsePrimitive hT
      (pathOperator (forcingUpdate c) w +
        pathOperator (internalUpdate c) (parameterResponse c hT w)) := by
  unfold parameterResponse
  simp only [ContinuousLinearMap.comp_apply]
  have h := linearResponse_eq hT (internalUpdate c) (responsePrimitive hT (pathOperator (forcingUpdate c) w))
  rw [volterraIntegral_eq_primitive] at h
  rwa [map_add, eq_comm]

theorem solve_isSolution (hT : 0 ≤ T) (w : ResponsePath T (ResponseStates Z P)) :
    c.IsSolution hT w (c.solve hT w) := by
  have hstate (t : Icc (0 : ℝ) T) :
      stateResponse c hT w t = statesAt c t (w t, parameterResponse c hT w t) := by
    simp only [stateResponse, ContinuousLinearMap.comp_apply, pathOperator_apply, joinInput_apply]
  refine ⟨?_, ?_, ?_⟩
  · intro t
    change (stateResponse c hT w t).1 = (w t).1 + c.C t (parameterResponse c hT w t) +
      volterraIntegral zero_le_one (c.A t) (stateResponse c hT w t).1
    rw [hstate, statesAt_apply, forwardAt_apply]
    exact (linearResponse_eq zero_le_one (c.A t) ((w t).1 + c.C t (parameterResponse c hT w t))).symm
  · intro t
    change (stateResponse c hT w t).2 = _
    simp only [solve, ContinuousLinearMap.prod_apply, hstate, statesAt_apply]
    rw [adjointAt_apply]
    exact (backwardResponse_eq (c.Aadj t) _).symm
  · intro t
    have hh := congrArg (fun q : ResponsePath T Q => q t) (parameterResponse_eq c hT w)
    change parameterResponse c hT w t = _ at hh
    simp only [solve, ContinuousLinearMap.prod_apply, responsePrimitive_apply, ContinuousMap.add_apply,
      pathOperator_apply, hstate] at hh ⊢
    rw [hh]
    congr 1
    funext r
    rw [← updateAt_split]
    rfl

/-- There are no other Hilbert-valued path solutions, including those not supplied with
bounded or continuous pointwise parameter representatives. -/
theorem isSolution_eq_solve (hT : 0 ≤ T) (w : ResponsePath T (ResponseStates Z P))
    (Y : ResponsePath T (ResponseStates Z P) × ResponsePath T Q)
    (hY : c.IsSolution hT w Y) : Y = c.solve hT w := by
  obtain ⟨hZ, hP, hQ⟩ := hY
  have hz (t : Icc (0 : ℝ) T) : (Y.1 t).1 = forwardAt c t (w t, Y.2 t) := by
    rw [forwardAt_apply]
    exact linearResponse_unique zero_le_one (c.A t) (hZ t).symm
  have hp (t : Icc (0 : ℝ) T) : (Y.1 t).2 = adjointAt c t (w t, Y.2 t) := by
    rw [adjointAt_apply, ← hz]
    exact backwardResponse_unique (c.Aadj t) (hP t).symm
  have hs (t : Icc (0 : ℝ) T) : Y.1 t = statesAt c t (w t, Y.2 t) := by
    rw [statesAt_apply]
    exact Prod.ext (hz t) (hp t)
  have hq : (c.parameterResponse hT) w = Y.2 := by
    change linearResponse hT (internalUpdate c) (responsePrimitive hT (pathOperator (forcingUpdate c) w)) = Y.2
    symm
    apply linearResponse_unique hT (internalUpdate c)
    rw [volterraIntegral_eq_primitive, ← map_add]
    ext t
    rw [responsePrimitive_apply, hQ]
    congr 1
    funext r
    simp only [ContinuousMap.add_apply, pathOperator_apply, hs]
    rw [← updateAt_split]
    rfl
  apply Prod.ext
  · apply ContinuousMap.ext
    intro t
    simpa only [solve, ContinuousLinearMap.prod_apply, stateResponse, ContinuousLinearMap.comp_apply,
      pathOperator_apply, joinInput_apply, hq] using hs t
  · exact hq.symm

theorem existsUnique_solution (hT : 0 ≤ T) (w : ResponsePath T (ResponseStates Z P)) :
    ∃! Y, c.IsSolution hT w Y :=
  ⟨c.solve hT w, c.solve_isSolution hT w, fun Y hY => c.isSolution_eq_solve hT w Y hY⟩

/-- The two-component path from (47a,b) is genuinely jointly continuous, not
just separately continuous. -/
theorem continuous_stateResponse_eval (hT : 0 ≤ T) (w : ResponsePath T (ResponseStates Z P)) :
    Continuous (fun a : Icc (0 : ℝ) T × ResponseDepth =>
      ((c.solve hT w).1 a.1).1 a.2) ∧
    Continuous (fun a : Icc (0 : ℝ) T × ResponseDepth =>
      ((c.solve hT w).1 a.1).2 a.2) := by
  let Y := (c.solve hT w).1
  have hY : Continuous (fun a : Icc (0 : ℝ) T × ResponseDepth => Y a.1) :=
    Y.continuous.comp continuous_fst
  exact ⟨continuous_eval.comp (hY.fst.prodMk continuous_snd),
      continuous_eval.comp (hY.snd.prodMk continuous_snd)⟩

omit [CompleteSpace Z] [CompleteSpace P] [CompleteSpace Q] in
/-- Full original forward equation for every time and depth. -/
theorem isSolution_forward_apply (hT : 0 ≤ T) {w : ResponsePath T (ResponseStates Z P)}
    {Y} (hY : c.IsSolution hT w Y) (t : Icc (0 : ℝ) T) (s : ResponseDepth) :
    (Y.1 t).1 s = (w t).1 s + c.C t (Y.2 t) s +
      ∫ r in 0..(s : ℝ), c.A t (continuumTimeClamp zero_le_one r)
        ((Y.1 t).1 (continuumTimeClamp zero_le_one r)) := by
  have h := congrArg (fun f : DepthResponse Z => f s) (hY.1 t)
  simpa only [ContinuousMap.add_apply, volterraIntegral_apply] using h

omit [CompleteSpace Z] [CompleteSpace P] [CompleteSpace Q] in
/-- Full original adjoint equation for every time and depth, with the
natural terminal lift and a literal suffix integral. -/
theorem isSolution_adjoint_apply (hT : 0 ≤ T) {w : ResponsePath T (ResponseStates Z P)}
    {Y} (hY : c.IsSolution hT w Y) (t : Icc (0 : ℝ) T) (s : ResponseDepth) :
    (Y.1 t).2 s = c.J ((Y.1 t).1 responseDepthOne) + ((w t).2 responseDepthOne - (w t).2 s) +
      c.B t (Y.1 t).1 s + c.D t (Y.2 t) s +
      ∫ r in (s : ℝ)..1, c.Aadj t (continuumTimeClamp zero_le_one r)
        ((Y.1 t).2 (continuumTimeClamp zero_le_one r)) := by
  have h := congrArg (fun f : DepthResponse P => f s) (hY.2.1 t)
  change (Y.1 t).2 s = c.J ((Y.1 t).1 responseDepthOne) + ((w t).2 responseDepthOne - (w t).2 s) +
      c.B t (Y.1 t).1 s + c.D t (Y.2 t) s +
      backwardVolterraIntegral (c.Aadj t) (Y.1 t).2 s at h
  simpa only [backwardVolterraIntegral_apply] using h

omit [CompleteSpace Z] [CompleteSpace P] [CompleteSpace Q] in
theorem isSolution_parameter_zero (hT : 0 ≤ T) {w : ResponsePath T (ResponseStates Z P)}
    {Y} (hY : c.IsSolution hT w Y) : Y.2 ⟨0, le_rfl, hT⟩ = 0 := by
  simpa only [intervalIntegral.integral_same] using hY.2.2 ⟨0, le_rfl, hT⟩

omit [CompleteSpace Z] [CompleteSpace P] [CompleteSpace Q] in
/-- The parameter equation read directly at an actual time. -/
theorem isSolution_parameter_apply (hT : 0 ≤ T) {w : ResponsePath T (ResponseStates Z P)}
    {Y} (hY : c.IsSolution hT w Y) (t : Icc (0 : ℝ) T) :
    Y.2 t = ∫ r in 0..(t : ℝ),
      c.M (continuumTimeClamp hT r) (Y.2 (continuumTimeClamp hT r)) +
        c.F (continuumTimeClamp hT r) (Y.1 (continuumTimeClamp hT r)) :=
  hY.2.2 t

end CoupledResponseCoefficients

end CompositionalNetwork.CLT
