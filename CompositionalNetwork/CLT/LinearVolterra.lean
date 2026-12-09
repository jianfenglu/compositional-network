module

public import CompositionalNetwork.ContinuumVolterra
import CompositionalNetwork.LLN.ParameterCouplingGronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Causal linear response with continuous coefficients on a compact time interval. -/

public section

namespace CompositionalNetwork.CLT

open Set MeasureTheory Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {T : ℝ}

/-- Henceforth the only time path space is the genuine continuous space on `[0,T]`. -/
abbrev ResponsePath (T : ℝ) (E : Type*) [TopologicalSpace E] := C(Icc (0 : ℝ) T, E)

/-- Extend the integrand continuously outside its constrained time interval using the clamp. -/
private def volterraIntegrand (hT : 0 ≤ T)
    (a : ResponsePath T (E →L[ℝ] E)) (g : ResponsePath T E) (r : ℝ) : E :=
  a (continuumTimeClamp hT r) (g (continuumTimeClamp hT r))

omit [CompleteSpace E] in
private theorem continuous_volterraIntegrand (hT : 0 ≤ T)
    (a : ResponsePath T (E →L[ℝ] E)) (g : ResponsePath T E) :
    Continuous (volterraIntegrand hT a g) :=
  (a.continuous.comp (continuous_continuumTimeClamp hT)).clm_apply
     (g.continuous.comp (continuous_continuumTimeClamp hT))

/-- The integrated linear operator before adding a forcing. -/
noncomputable def volterraIntegral (hT : 0 ≤ T)
    (a : ResponsePath T (E →L[ℝ] E)) (g : ResponsePath T E) : ResponsePath T E :=
  ⟨fun t => ∫ r in 0..(t : ℝ), volterraIntegrand hT a g r,
   (intervalIntegral.continuous_primitive
     (fun u v => (continuous_volterraIntegrand hT a g).intervalIntegrable u v) 0).comp
       continuous_subtype_val⟩

omit [CompleteSpace E] in
@[simp] theorem volterraIntegral_apply (hT : 0 ≤ T)
    (a : ResponsePath T (E →L[ℝ] E)) (g : ResponsePath T E)
    (t : Icc (0 : ℝ) T) :
    volterraIntegral hT a g t =
      ∫ r in 0..(t : ℝ), a (continuumTimeClamp hT r) (g (continuumTimeClamp hT r)) :=
  by unfold volterraIntegral volterraIntegrand; rfl

omit [CompleteSpace E] in
private theorem norm_volterraIntegral_apply_le (hT : 0 ≤ T)
    (a : ResponsePath T (E →L[ℝ] E)) (g : ResponsePath T E) (t : Icc (0 : ℝ) T) :
    ‖volterraIntegral hT a g t‖ ≤ ‖a‖ * (∫ r in 0..(t : ℝ), ‖g (continuumTimeClamp hT r)‖) := by
  rw [volterraIntegral_apply, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm t.property.1).trans ?_
  apply intervalIntegral.integral_mono_on t.property.1
  · exact (continuous_volterraIntegrand hT a g).norm.intervalIntegrable _ _
  · exact (continuous_const.mul
      (g.continuous.comp (continuous_continuumTimeClamp hT)).norm).intervalIntegrable _ _
  · intro r _
    exact ((a _).le_opNorm (g _)).trans
      (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm a _) (norm_nonneg _))

omit [CompleteSpace E] in
private theorem volterraIntegral_add (hT : 0 ≤ T)
    (a : ResponsePath T (E →L[ℝ] E)) (g h : ResponsePath T E) :
    volterraIntegral hT a (g + h) = volterraIntegral hT a g + volterraIntegral hT a h := by
  ext t
  simp only [volterraIntegral_apply, ContinuousMap.add_apply, map_add]
  exact intervalIntegral.integral_add ((continuous_volterraIntegrand hT a g).intervalIntegrable _ _)
      ((continuous_volterraIntegrand hT a h).intervalIntegrable _ _)

omit [CompleteSpace E] in
private theorem volterraIntegral_smul (hT : 0 ≤ T)
    (a : ResponsePath T (E →L[ℝ] E)) (c : ℝ) (g : ResponsePath T E) :
    volterraIntegral hT a (c • g) = c • volterraIntegral hT a g := by
  ext t
  simp only [volterraIntegral_apply, ContinuousMap.smul_apply, map_smul,
    intervalIntegral.integral_smul]

omit [CompleteSpace E] in
private theorem volterraIntegral_sub (hT : 0 ≤ T)
    (a : ResponsePath T (E →L[ℝ] E)) (g h : ResponsePath T E) :
    volterraIntegral hT a (g - h) = volterraIntegral hT a g - volterraIntegral hT a h := by
  ext t
  simp only [volterraIntegral_apply, ContinuousMap.sub_apply, map_sub]
  exact intervalIntegral.integral_sub ((continuous_volterraIntegrand hT a g).intervalIntegrable _ _)
      ((continuous_volterraIntegrand hT a h).intervalIntegrable _ _)

/-- Existence and uniqueness for the additive forcing equation on the full horizon. -/
theorem existsUnique_linearResponse (hT : 0 ≤ T)
    (a : ResponsePath T (E →L[ℝ] E)) (w : ResponsePath T E) :
    ∃! g : ResponsePath T E, w + volterraIntegral hT a g = g := by
  apply existsUnique_fixedPoint_of_volterra hT (norm_nonneg a)
      (fun g : ResponsePath T E => w + volterraIntegral hT a g)
  intro g h t
  simp only [ContinuousMap.add_apply, add_sub_add_left_eq_sub]
  simpa only [volterraIntegral_sub, ContinuousMap.sub_apply] using
    norm_volterraIntegral_apply_le hT a (g - h) t

omit [CompleteSpace E] in
private theorem linearResponse_norm_le_at (hT : 0 ≤ T)
    (a : ResponsePath T (E →L[ℝ] E)) {w g : ResponsePath T E}
    (hg : w + volterraIntegral hT a g = g) (t : Icc (0 : ℝ) T) :
    ‖g t‖ ≤ ‖w‖ * Real.exp (‖a‖ * (t : ℝ)) := by
  let i : ℝ → ℝ := fun r => ‖g (continuumTimeClamp hT r)‖
  let u : ℝ → ℝ := fun r => ‖a‖ * (∫ x in 0..r, i x)
  have hi : Continuous i := (g.continuous.comp (continuous_continuumTimeClamp hT)).norm
  have hbounded (s : Icc (0 : ℝ) T) : ‖g s‖ ≤ ‖w‖ + u s := by
    have he := congrArg (fun f : ResponsePath T E => f s) hg
    change w s + volterraIntegral hT a g s = g s at he
    calc
      ‖g s‖ ≤ ‖w s‖ + ‖volterraIntegral hT a g s‖ := he ▸ norm_add_le _ _
      _ ≤ ‖w‖ + u s := add_le_add (ContinuousMap.norm_coe_le_norm w _)
          (norm_volterraIntegral_apply_le hT a g s)
  have hu : Continuous u := continuous_const.mul
      (intervalIntegral.continuous_primitive (fun x y => hi.intervalIntegrable x y) 0)
  have hu0 : u 0 = 0 := by simp [u]
  have hD (s : ℝ) : HasDerivAt u (‖a‖ * i s) s := by
    exact (intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable 0 s)
      hi.stronglyMeasurable.stronglyMeasurableAtFilter hi.continuousAt).const_mul _
  have hDiff (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) : ‖a‖ * i s ≤ ‖a‖ * (u s + ‖w‖) := by
    have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le⟩
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg a)
    simpa only [i, coe_continuumTimeClamp hT hs', add_comm] using
      hbounded (continuumTimeClamp hT s)
  have hum := parameterCoupling_scalar_gronwall hT hu.continuousOn hu0
    (fun s _ => hD s) hDiff t t.property
  calc
    ‖g t‖ ≤ ‖w‖ + u t := hbounded t
    _ ≤ ‖w‖ + ‖w‖ * (Real.exp (‖a‖ * (t : ℝ)) - 1) := add_le_add_right hum _
    _ = ‖w‖ * Real.exp (‖a‖ * (t : ℝ)) := by ring

omit [CompleteSpace E] in
private theorem linearResponse_path_norm_le (hT : 0 ≤ T)
    (a : ResponsePath T (E →L[ℝ] E)) {w g : ResponsePath T E}
    (hg : w + volterraIntegral hT a g = g) :
    ‖g‖ ≤ Real.exp (‖a‖ * T) * ‖w‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).mpr
  intro t
  apply (linearResponse_norm_le_at hT a hg t).trans
  rw [mul_comm (Real.exp _) ‖w‖]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.property.2 (norm_nonneg a))) (norm_nonneg _)

/-- This is the actual continuous linear inverse of the integral equation,
not a hypothesis of solvability or a restriction to a small time horizon. -/
noncomputable def linearResponse (hT : 0 ≤ T) (a : ResponsePath T (E →L[ℝ] E)) :
    ResponsePath T E →L[ℝ] ResponsePath T E :=
  let g := fun w => Classical.choose (existsUnique_linearResponse hT a w)
  let hg := fun w => Classical.choose_spec (existsUnique_linearResponse hT a w)
  let f : ResponsePath T E →ₗ[ℝ] ResponsePath T E :=
    { toFun := g
      map_add' := by
        intro u v
        symm
        apply (hg (u + v)).2
        have hu : u + volterraIntegral hT a (g u) = g u := (hg u).1
        have hv : v + volterraIntegral hT a (g v) = g v := (hg v).1
        rw [volterraIntegral_add]
        calc
          u + v + (volterraIntegral hT a (g u) + volterraIntegral hT a (g v)) =
              (u + volterraIntegral hT a (g u)) +
                (v + volterraIntegral hT a (g v)) := by abel
          _ = g u + g v := by rw [hu, hv]
      map_smul' := by
        intro c u
        symm
        apply (hg (c • u)).2
        have hu : u + volterraIntegral hT a (g u) = g u := (hg u).1
        simp only [RingHom.id_apply, volterraIntegral_smul, ← smul_add, hu] }
  f.mkContinuous (Real.exp (‖a‖ * T)) (fun w =>
    linearResponse_path_norm_le hT a (hg w).1)

theorem linearResponse_eq (hT : 0 ≤ T) (a : ResponsePath T (E →L[ℝ] E))
    (w : ResponsePath T E) :
    w + volterraIntegral hT a (linearResponse hT a w) = linearResponse hT a w :=
  (Classical.choose_spec (existsUnique_linearResponse hT a w)).1

theorem linearResponse_unique (hT : 0 ≤ T) (a : ResponsePath T (E →L[ℝ] E))
    {w g : ResponsePath T E} (hg : w + volterraIntegral hT a g = g) :
    g = linearResponse hT a w :=
  (Classical.choose_spec (existsUnique_linearResponse hT a w)).2 g hg

theorem norm_linearResponse_le (hT : 0 ≤ T) (a : ResponsePath T (E →L[ℝ] E)) :
    ‖linearResponse hT a‖ ≤ Real.exp (‖a‖ * T) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro w
  exact linearResponse_path_norm_le hT a (linearResponse_eq hT a w)

omit [CompleteSpace E] in
theorem norm_volterraIntegral_le (hT : 0 ≤ T)
    (a : ResponsePath T (E →L[ℝ] E)) (g : ResponsePath T E) :
    ‖volterraIntegral hT a g‖ ≤ (T * ‖a‖) * ‖g‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  apply (norm_volterraIntegral_apply_le hT a g t).trans
  have h : (∫ r in 0..(t : ℝ), ‖g (continuumTimeClamp hT r)‖) ≤ (t : ℝ) * ‖g‖ := by
    calc
      _ ≤ ∫ _r in 0..(t : ℝ), ‖g‖ :=
        intervalIntegral.integral_mono_on t.property.1
          ((g.continuous.comp (continuous_continuumTimeClamp hT)).norm.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) (fun _ _ => ContinuousMap.norm_coe_le_norm _ _)
      _ = (t : ℝ) * ‖g‖ := by simp [intervalIntegral.integral_const, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg a)).trans ?_
  calc
    ‖a‖ * ((t : ℝ) * ‖g‖) ≤ ‖a‖ * (T * ‖g‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg g)) (norm_nonneg a)
    _ = (T * ‖a‖) * ‖g‖ := by ring

omit [CompleteSpace E] in
theorem volterraIntegral_sub_coeff (hT : 0 ≤ T)
    (a b : ResponsePath T (E →L[ℝ] E)) (g : ResponsePath T E) :
    volterraIntegral hT (a - b) g = volterraIntegral hT a g - volterraIntegral hT b g := by
  ext t
  simp only [volterraIntegral_apply, ContinuousMap.sub_apply, ContinuousLinearMap.sub_apply]
  exact intervalIntegral.integral_sub ((continuous_volterraIntegrand hT a g).intervalIntegrable _ _)
      ((continuous_volterraIntegrand hT b g).intervalIntegrable _ _)

theorem linearResponse_sub_coeff (hT : 0 ≤ T)
    (a b : ResponsePath T (E →L[ℝ] E)) (w : ResponsePath T E) :
    linearResponse hT a w - linearResponse hT b w =
      linearResponse hT a (volterraIntegral hT (a - b) (linearResponse hT b w)) := by
  apply linearResponse_unique hT a
  rw [volterraIntegral_sub, volterraIntegral_sub_coeff]
  have h₁ := linearResponse_eq hT a w
  have h₂ := linearResponse_eq hT b w
  calc
    _ = (w + volterraIntegral hT a (linearResponse hT a w)) -
        (w + volterraIntegral hT b (linearResponse hT b w)) := by abel
    _ = _ := by rw [h₁, h₂]

/-- Resolvent identity and operator-norm stability in the coefficient path. -/
theorem norm_linearResponse_sub_le (hT : 0 ≤ T) (a b : ResponsePath T (E →L[ℝ] E)) :
    ‖linearResponse hT a - linearResponse hT b‖ ≤
      T * Real.exp (‖a‖ * T) * Real.exp (‖b‖ * T) * ‖a - b‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [ContinuousLinearMap.sub_apply, linearResponse_sub_coeff]
  calc
    _ ≤ Real.exp (‖a‖ * T) * ‖volterraIntegral hT (a - b) (linearResponse hT b w)‖ :=
      linearResponse_path_norm_le hT a (linearResponse_eq hT a _)
    _ ≤ Real.exp (‖a‖ * T) * ((T * ‖a - b‖) * ‖linearResponse hT b w‖) :=
      mul_le_mul_of_nonneg_left (norm_volterraIntegral_le hT _ _) (Real.exp_pos _).le
    _ ≤ Real.exp (‖a‖ * T) * ((T * ‖a - b‖) * (Real.exp (‖b‖ * T) * ‖w‖)) := by
      gcongr
      exact linearResponse_path_norm_le hT b (linearResponse_eq hT b _)
    _ = _ := by ring

/-- Compact parameter families of resolvents stay norm-continuous. -/
theorem continuous_linearResponse {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (hT : 0 ≤ T) (a : C(X, ResponsePath T (E →L[ℝ] E))) :
    Continuous (fun x => linearResponse hT (a x)) := by
  have haNorm : Continuous (fun x : X => ‖a x‖) := (continuous_norm (E := ResponsePath T (E →L[ℝ] E))).comp a.continuous
  obtain ⟨K, hK⟩ := (isCompact_range haNorm).bddAbove
  let g : Set.range a → (ResponsePath T E →L[ℝ] ResponsePath T E) :=
    fun x => linearResponse hT x.val
  have hk : LipschitzWith
      ⟨T * Real.exp (K * T) * Real.exp (K * T), by positivity⟩
      g := by
    refine LipschitzWith.of_dist_le_mul (f := g) fun x y => ?_
    obtain ⟨u, hu⟩ := x.property
    obtain ⟨v, hv⟩ := y.property
    change dist (linearResponse hT x.val) (linearResponse hT y.val) ≤
      (T * Real.exp (K * T) * Real.exp (K * T)) * dist x.val y.val
    rw [dist_eq_norm (linearResponse hT x.val), dist_eq_norm x.val, ← hu, ← hv]
    refine (norm_linearResponse_sub_le hT _ _).trans ?_
    gcongr
    · exact hK ⟨u, rfl⟩
    · exact hK ⟨v, rfl⟩
  exact hk.continuous.comp (a.continuous.subtype_mk fun x => ⟨x, rfl⟩)

end CompositionalNetwork.CLT
