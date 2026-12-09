module

public import CompositionalNetwork.CLT.CoupledResponse
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The actual parameter representative from the bounded-label response

The bounded representative is constructed after solving on the full Hilbert
space. Compatibility of the operators identifies its L² class with that
solution. Thus existence of a representative never restricts Hilbert-space
uniqueness.
-/

public section

set_option synthInstance.maxSize 512

namespace CompositionalNetwork.CLT

open Set MeasureTheory

variable {X E Z P Q : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
variable {T : ℝ}

/-- Continuous, bounded realization of the two parameter coefficients.
The `mt` formula guarantees that one point of the representative obeys
its own literal ODE. `class` is instantiated by the ordinary Mathlib L² map
below (it need not be injective). -/
structure PointwiseParameterCoefficients (X E : Type*) [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (c : CoupledResponseCoefficients T Z P Q) where
  toClass : (BoundedContinuousFunction X E) →L[ℝ] Q
  m : ResponsePath T ((BoundedContinuousFunction X E) →L[ℝ] (BoundedContinuousFunction X E))
  f : ResponsePath T (ResponseStates Z P →L[ℝ] (BoundedContinuousFunction X E))
  mt : X → ResponsePath T (E →L[ℝ] E)
  m_apply (t : Icc (0 : ℝ) T) (u : BoundedContinuousFunction X E) (x : X) : m t u x = mt x t (u x)
  m_compat (t : Icc (0 : ℝ) T) (u : BoundedContinuousFunction X E) : toClass (m t u) = c.M t (toClass u)
  f_compat (t : Icc (0 : ℝ) T) (g : ResponseStates Z P) : toClass (f t g) = c.F t g

namespace PointwiseParameterCoefficients

variable {c : CoupledResponseCoefficients T Z P Q}
variable (l : PointwiseParameterCoefficients X E c)

private noncomputable def liftForcing (hT : 0 ≤ T) :
    ResponsePath T (ResponseStates Z P) →L[ℝ] ResponsePath T (BoundedContinuousFunction X E) :=
  (responsePrimitive hT).comp (pathOperator l.f)

/-- Solve the parameter response in bounded continuous labels with the actual Y state forcing. -/
noncomputable def profile (hT : 0 ≤ T) :
    ResponsePath T (ResponseStates Z P) →L[ℝ] ResponsePath T (BoundedContinuousFunction X E) :=
  (linearResponse hT l.m).comp (liftForcing l hT)

noncomputable def profileRhs (hT : 0 ≤ T) (g : ResponsePath T (ResponseStates Z P)) :
    ResponsePath T (BoundedContinuousFunction X E) :=
  pathOperator l.m (l.profile hT g) + pathOperator l.f g

omit [CompleteSpace Z] [CompleteSpace P] [CompleteSpace Q] in
theorem profile_primitive (hT : 0 ≤ T) (g : ResponsePath T (ResponseStates Z P)) :
    l.profile hT g = responsePrimitive hT (profileRhs l hT g) := by
  unfold profileRhs profile liftForcing
  simp only [ContinuousLinearMap.comp_apply]
  have h := linearResponse_eq hT l.m (responsePrimitive hT (pathOperator l.f g))
  rw [volterraIntegral_eq_primitive] at h
  rw [map_add, add_comm]
  exact h.symm

omit [CompleteSpace Z] [CompleteSpace P] [CompleteSpace Q] in
/-- Jointly continuous, and in particular jointly Borel measurable, as a function of time and label. -/
theorem continuous_profile_eval (hT : 0 ≤ T) (g : ResponsePath T (ResponseStates Z P)) :
    Continuous (fun u : Icc (0 : ℝ) T × X => l.profile hT g u.1 u.2) :=
  continuous_eval.comp ((l.profile hT g).continuous.comp continuous_fst |>.prodMk continuous_snd)

omit [CompleteSpace Z] [CompleteSpace P] [CompleteSpace Q] in
theorem profile_zero (hT : 0 ≤ T) (g : ResponsePath T (ResponseStates Z P)) :
    l.profile hT g ⟨0, le_rfl, hT⟩ = 0 := by
  have h := congrArg (fun v : ResponsePath T (BoundedContinuousFunction X E) => v ⟨0, le_rfl, hT⟩)
    (profile_primitive l hT g)
  simpa only [responsePrimitive_apply, intervalIntegral.integral_same] using h

omit [CompleteSpace Z] [CompleteSpace P] [CompleteSpace Q] in
/-- The original unmarked parameter state, without uniform bounds on its initial label. -/
theorem profile_hasDerivWithinAt (hT : 0 ≤ T)
    (g : ResponsePath T (ResponseStates Z P)) (x : X) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun r => l.profile hT g (continuumTimeClamp hT r) x)
      (l.mt x t (l.profile hT g t x) + l.f t (g t) x) (Icc 0 T) t := by
  let a := profileRhs l hT g
  have hd := hasDerivAt_responsePrimitive_ambient hT a (t : ℝ)
  let L : (BoundedContinuousFunction X E) →L[ℝ] E := BoundedContinuousFunction.evalCLM ℝ x
  have h := L.hasFDerivAt.comp_hasDerivAt (t : ℝ) hd
  have ht : continuumTimeClamp hT (t : ℝ) = t :=
    Subtype.ext (coe_continuumTimeClamp hT t.property)
  have h' : HasDerivWithinAt (fun r => L (∫ s in 0..r, a (continuumTimeClamp hT s)))
      (L (a t)) (Icc 0 T) (t : ℝ) := by
    simpa only [Function.comp_def, ht] using h.hasDerivWithinAt
  have lval : L (a t) = l.mt x t (l.profile hT g t x) + l.f t (g t) x := by
    simp only [a, profileRhs, ContinuousMap.add_apply, pathOperator_apply, map_add]
    change l.m t (l.profile hT g t) x + l.f t (g t) x = _
    rw [l.m_apply]
  rw [lval] at h'
  apply h'.congr_of_mem _ t.property
  intro r hr
  have hval := congrArg (fun v : ResponsePath T (BoundedContinuousFunction X E) => L (v (continuumTimeClamp hT r)))
    (profile_primitive l hT g)
  change l.profile hT g (continuumTimeClamp hT r) x =
    L (responsePrimitive hT (profileRhs l hT g) (continuumTimeClamp hT r)) at hval
  rw [hval, responsePrimitive_apply, coe_continuumTimeClamp hT hr]

omit [CompleteSpace Z] [CompleteSpace P] [CompleteSpace Q] in
/-- A literal C¹ pointwise IVP has at most one solution, including both time endpoints. -/
theorem pointwise_ivp_eq (hT : 0 ≤ T)
    (g : ResponsePath T (ResponseStates Z P)) (x : X) (v : ResponsePath T E)
    (hzero : v ⟨0, le_rfl, hT⟩ = 0)
    (hderiv : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (fun s => v (continuumTimeClamp hT s))
        (l.mt x t (v t) + l.f t (g t) x) (Icc 0 T) t) :
    ∀ t : Icc (0 : ℝ) T, v t = l.profile hT g t x := by
  let f : ResponsePath T E := ⟨fun t => l.f t (g t) x,
    (BoundedContinuousFunction.evalCLM ℝ x : BoundedContinuousFunction X E →L[ℝ] E).continuous.comp
      (l.f.continuous.clm_apply g.continuous)⟩
  have hcore (k : ResponsePath T E) (hk0 : k ⟨0, le_rfl, hT⟩ = 0)
      (hkD : ∀ t : Icc (0 : ℝ) T, HasDerivWithinAt (fun s => k (continuumTimeClamp hT s))
        (l.mt x t (k t) + f t) (Icc 0 T) t) :
      k = linearResponse hT (l.mt x) (responsePrimitive hT f) := by
    apply linearResponse_unique
    rw [volterraIntegral_eq_primitive, ← map_add]
    apply ContinuousMap.ext
    intro t
    rw [responsePrimitive_apply]
    simp only [ContinuousMap.add_apply, pathOperator_apply]
    let u (r : ℝ) := k (continuumTimeClamp hT r)
    let a (r : ℝ) := l.mt x (continuumTimeClamp hT r) (u r) + f (continuumTimeClamp hT r)
    have hau : Continuous a :=
      (((l.mt x).continuous.clm_apply k.continuous).add f.continuous).comp
        (continuous_continuumTimeClamp hT)
    have hu : Continuous u := k.continuous.comp (continuous_continuumTimeClamp hT)
    have huD (r : ℝ) (hr : r ∈ Ioo 0 (t : ℝ)) :
        HasDerivWithinAt u (a r) (Ioi r) r := by
      have hrt : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans_le t.property.2⟩
      have hrc : (continuumTimeClamp hT r : ℝ) = r :=
        coe_continuumTimeClamp hT ⟨hrt.1.le, hrt.2.le⟩
      have hh := hkD (continuumTimeClamp hT r)
      rw [hrc] at hh
      exact (hh.hasDerivAt (Icc_mem_nhds hrt.1 hrt.2)).hasDerivWithinAt
    have hintegral := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le t.property.1
      hu.continuousOn huD (hau.intervalIntegrable 0 (t : ℝ))
    have hu0 : u 0 = 0 := by
      have heq : continuumTimeClamp hT 0 = (⟨0, le_rfl, hT⟩ : Icc (0 : ℝ) T) :=
        Subtype.ext (coe_continuumTimeClamp hT ⟨le_rfl, hT⟩)
      simpa only [u, heq] using hk0
    have hut : u t = k t := by
      exact congrArg k (Subtype.ext (coe_continuumTimeClamp hT t.property))
    rw [hu0, sub_zero, hut] at hintegral
    change (∫ r in 0..(t : ℝ), f (continuumTimeClamp hT r) +
      l.mt x (continuumTimeClamp hT r) (u r)) = k t
    exact (intervalIntegral.integral_congr (fun r _ => add_comm _ _)).trans hintegral
  let q : ResponsePath T E := ⟨fun t => l.profile hT g t x,
    (BoundedContinuousFunction.evalCLM ℝ x : BoundedContinuousFunction X E →L[ℝ] E).continuous.comp
      (l.profile hT g).continuous⟩
  have hq0 : q ⟨0, le_rfl, hT⟩ = 0 := by
    change l.profile hT g ⟨0, le_rfl, hT⟩ x = 0
    rw [profile_zero]
    rfl
  have hv := hcore v hzero hderiv
  have hq := hcore q hq0 (profile_hasDerivWithinAt l hT g x)
  intro t
  exact congrArg (fun k : ResponsePath T E => k t) (hv.trans hq.symm)

omit [CompleteSpace Z] [CompleteSpace P] [CompleteSpace Q] in
/-- Boundedness is with respect to the forcing sup norm, not to an L² norm
of a representative guessed after the fact. -/
theorem profile_point_bound (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : ResponsePath T (ResponseStates Z P))
      (t : Icc (0 : ℝ) T) (x : X), ‖l.profile hT g t x‖ ≤ C * ‖g‖ := by
  obtain ⟨C, hC, hbound⟩ := ContinuousLinearMap.bound (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := ResponsePath T (ResponseStates Z P)) (F := ResponsePath T (BoundedContinuousFunction X E))
      (l.profile hT)
  exact ⟨C, hC, fun g t x => ((l.profile hT g t).norm_coe_le_norm x).trans
    ((ContinuousMap.norm_coe_le_norm (l.profile hT g) t).trans (hbound g))⟩

/-- Identification with the unrestricted Hilbert solution. -/
theorem class_profile_eq (hT : 0 ≤ T) (w : ResponsePath T (ResponseStates Z P))
    (t : Icc (0 : ℝ) T) :
    l.toClass (l.profile hT ((c.solve hT w).1) t) = (c.solve hT w).2 t := by
  let Y := c.solve hT w
  let G := Y.1
  let q := l.profile hT G
  let u := pathOperator (.const (Icc (0 : ℝ) T) l.toClass) q
  let f := responsePrimitive hT (pathOperator c.F G)
  have hu : f + volterraIntegral hT c.M u = u := by
    have hi := congrArg (pathOperator (.const (Icc (0 : ℝ) T) l.toClass))
      (profile_primitive l hT G)
    change u = _ at hi
    rw [responsePrimitive_map] at hi
    unfold f
    rw [volterraIntegral_eq_primitive, ← map_add]
    calc
      _ = responsePrimitive hT (pathOperator (.const (Icc (0 : ℝ) T) l.toClass) (profileRhs l hT G)) := by
        congr 1
        apply ContinuousMap.ext
        intro s
        simp only [ContinuousMap.add_apply, pathOperator_apply, ContinuousMap.const_apply,
          profileRhs, map_add, u, q, l.m_compat, l.f_compat]
        abel
      _ = u := hi.symm
  have hY : f + volterraIntegral hT c.M Y.2 = Y.2 := by
    have hy : c.IsSolution hT w Y := c.solve_isSolution hT w
    have h := c.isSolution_parameter_apply hT hy
    apply ContinuousMap.ext
    intro s
    simp only [ContinuousMap.add_apply, f, responsePrimitive_apply, pathOperator_apply,
      volterraIntegral_apply]
    rw [← intervalIntegral.integral_add]
    · refine (intervalIntegral.integral_congr (fun r _ => add_comm _ _)).trans (h s).symm
    · exact ((c.F.continuous.clm_apply G.continuous).comp
          (continuous_continuumTimeClamp hT)).intervalIntegrable _ _
    · exact ((c.M.continuous.clm_apply Y.2.continuous).comp
          (continuous_continuumTimeClamp hT)).intervalIntegrable _ _
  have heq : u = Y.2 := (linearResponse_unique hT c.M hu).trans
    (linearResponse_unique hT c.M hY).symm
  have h := congrArg (fun v : ResponsePath T Q => v t) heq
  simpa only [u, q, G, Y, pathOperator_apply, ContinuousMap.const_apply] using h

/-- The bound in Proposition 4.3 uses one constant independent of w for
both full depth states and the actual pointwise parameter representative. -/
theorem joint_response_bound (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : ResponsePath T (ResponseStates Z P))
      (t : Icc (0 : ℝ) T) (x : X),
      ‖pathOperator (.const _ (ContinuousLinearMap.fst ℝ (DepthResponse Z) (DepthResponse P)))
         ((c.solve hT w).1)‖ +
      ‖pathOperator (.const _ (ContinuousLinearMap.snd ℝ (DepthResponse Z) (DepthResponse P)))
         ((c.solve hT w).1)‖ +
      ‖l.profile hT ((c.solve hT w).1) t x‖ ≤ C * ‖w‖ := by
  obtain ⟨Cp, hCp, hp⟩ := profile_point_bound l hT
  obtain ⟨Cq, hCq, hq⟩ := ContinuousLinearMap.bound (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := ResponsePath T (ResponseStates Z P))
    (F := ResponsePath T (ResponseStates Z P) × ResponsePath T Q) (c.solve hT)
  refine ⟨(2 + Cp) * Cq, by positivity, ?_⟩
  intro w t x
  let Y := c.solve hT w
  have h₁ : ‖pathOperator (.const _ (ContinuousLinearMap.fst ℝ (DepthResponse Z) (DepthResponse P)))
      Y.1‖ ≤ ‖Y.1‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg Y.1)).mpr
    intro s
    rw [pathOperator_apply, ContinuousMap.const_apply]
    change ‖(Y.1 s).1‖ ≤ ‖Y.1‖
    exact (norm_fst_le (Y.1 s)).trans (ContinuousMap.norm_coe_le_norm Y.1 s)
  have h₂ : ‖pathOperator (.const _ (ContinuousLinearMap.snd ℝ (DepthResponse Z) (DepthResponse P)))
      Y.1‖ ≤ ‖Y.1‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg Y.1)).mpr
    intro s
    rw [pathOperator_apply, ContinuousMap.const_apply]
    change ‖(Y.1 s).2‖ ≤ ‖Y.1‖
    exact (norm_snd_le (Y.1 s)).trans (ContinuousMap.norm_coe_le_norm Y.1 s)
  have hb : ‖Y.1‖ ≤ Cq * ‖w‖ := (norm_fst_le Y).trans (hq w)
  calc
    _ ≤ ‖Y.1‖ + ‖Y.1‖ + Cp * ‖Y.1‖ := add_le_add (add_le_add h₁ h₂) (hp Y.1 t x)
    _ = (2 + Cp) * ‖Y.1‖ := by ring
    _ ≤ (2 + Cp) * (Cq * ‖w‖) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

end PointwiseParameterCoefficients

section CanonicalClass

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopologyEither X E]
variable (ν : Measure X) [IsProbabilityMeasure ν]

/-- The canonical Hilbert-space quotient, for the actual initial depth-label law. -/
noncomputable def responseParameterToL2 : (BoundedContinuousFunction X E) →L[ℝ] Lp E 2 ν :=
  BoundedContinuousFunction.toLp 2 ν ℝ

omit [CompleteSpace E] in
theorem responseParameterToL2_rep (q : BoundedContinuousFunction X E) :
    responseParameterToL2 ν q =ᵐ[ν] q :=
  BoundedContinuousFunction.coeFn_toLp 2 ν ℝ q

end CanonicalClass

end CompositionalNetwork.CLT
