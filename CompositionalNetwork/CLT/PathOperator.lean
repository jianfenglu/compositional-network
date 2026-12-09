module

public import CompositionalNetwork.CLT.LinearVolterra
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Bounded linear operations on paths, and the literal causal primitive. -/

public section

namespace CompositionalNetwork.CLT

open Set MeasureTheory

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Apply a norm-continuous operator-valued path pointwise. -/
noncomputable def pathOperator (a : C(X, E →L[ℝ] F)) : C(X, E) →L[ℝ] C(X, F) :=
  let L : C(X, E) →ₗ[ℝ] C(X, F) :=
    { toFun := fun x => ⟨fun t => a t (x t), a.continuous.clm_apply x.continuous⟩
      map_add' := fun x y => ContinuousMap.ext (fun t => (a t).map_add (x t) (y t))
      map_smul' := fun c x => ContinuousMap.ext (fun t => (a t).map_smul c (x t)) }
  L.mkContinuous ‖a‖ (by
    intro x
    apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg a) (norm_nonneg x))).mpr
    intro t
    change ‖a t (x t)‖ ≤ ‖a‖ * ‖x‖
    exact ((a t).le_opNorm (x t)).trans
      (mul_le_mul (ContinuousMap.norm_coe_le_norm a t) (ContinuousMap.norm_coe_le_norm x t)
        (norm_nonneg (x t)) (norm_nonneg a)))

@[simp] theorem pathOperator_apply (a : C(X, E →L[ℝ] F)) (x : C(X, E)) (t : X) :
    pathOperator a x t = a t (x t) := by
  unfold pathOperator
  rfl

section Primitive
variable {T : ℝ}

omit [NormedSpace ℝ E] in
private theorem continuous_responseClamp (hT : 0 ≤ T) (g : ResponsePath T E) :
    Continuous (fun r => g (continuumTimeClamp hT r)) :=
  g.continuous.comp (continuous_continuumTimeClamp hT)

/-- The indefinite Bochner integral on the finite physical time interval. -/
noncomputable def responsePrimitive (hT : 0 ≤ T) : ResponsePath T E →L[ℝ] ResponsePath T E :=
  let L : ResponsePath T E →ₗ[ℝ] ResponsePath T E :=
    { toFun := fun u => ⟨fun t => ∫ r in 0..(t : ℝ), u (continuumTimeClamp hT r),
        (intervalIntegral.continuous_primitive
        (fun x y => (continuous_responseClamp hT u).intervalIntegrable x y) 0).comp
          continuous_subtype_val⟩
      map_add' := fun u v => ContinuousMap.ext (fun t => by
        change (∫ r in 0..(t : ℝ), u (continuumTimeClamp hT r) + v (continuumTimeClamp hT r)) =
          (∫ r in 0..(t : ℝ), u (continuumTimeClamp hT r)) +
            (∫ r in 0..(t : ℝ), v (continuumTimeClamp hT r))
        exact intervalIntegral.integral_add ((continuous_responseClamp hT u).intervalIntegrable _ _)
          ((continuous_responseClamp hT v).intervalIntegrable _ _))
      map_smul' := fun c u => ContinuousMap.ext (fun t => by
        change (∫ r in 0..(t : ℝ), c • u (continuumTimeClamp hT r)) =
          c • (∫ r in 0..(t : ℝ), u (continuumTimeClamp hT r))
        exact intervalIntegral.integral_smul c _) }
  L.mkContinuous T (by
    intro u
    apply (ContinuousMap.norm_le _ (mul_nonneg hT (norm_nonneg u))).mpr
    intro t
    change ‖∫ r in 0..(t : ℝ), u (continuumTimeClamp hT r)‖ ≤ T * ‖u‖
    refine (intervalIntegral.norm_integral_le_integral_norm t.property.1).trans ?_
    calc
      _ ≤ ∫ _r in 0..(t : ℝ), ‖u‖ :=
        intervalIntegral.integral_mono_on t.property.1
          ((continuous_responseClamp hT u).norm.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)
          (fun _ _ => ContinuousMap.norm_coe_le_norm _ _)
      _ = (t : ℝ) * ‖u‖ := by simp [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ T * ‖u‖ := mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg u))

@[simp] theorem responsePrimitive_apply (hT : 0 ≤ T) (u : ResponsePath T E)
    (t : Icc (0 : ℝ) T) :
    responsePrimitive hT u t = ∫ r in 0..(t : ℝ), u (continuumTimeClamp hT r) := by
  unfold responsePrimitive
  rfl

theorem volterraIntegral_eq_primitive (hT : 0 ≤ T)
    (a : ResponsePath T (E →L[ℝ] E)) (g : ResponsePath T E) :
    volterraIntegral hT a g = responsePrimitive hT (pathOperator a g) := by
  ext t
  simp

theorem responsePrimitive_map (hT : 0 ≤ T) [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℝ] F) (u : ResponsePath T E) :
    pathOperator (.const _ L) (responsePrimitive hT u) =
      responsePrimitive hT (pathOperator (.const _ L) u) := by
  ext t
  simp only [pathOperator_apply, responsePrimitive_apply, ContinuousMap.const_apply]
  exact (L.intervalIntegral_comp_comm ((continuous_responseClamp hT u).intervalIntegrable _ _)).symm

theorem hasDerivAt_responsePrimitive_ambient (hT : 0 ≤ T) [CompleteSpace E]
    (u : ResponsePath T E) (t : ℝ) :
    HasDerivAt (fun s => ∫ r in 0..s, u (continuumTimeClamp hT r))
      (u (continuumTimeClamp hT t)) t :=
  let hu := continuous_responseClamp hT u
  intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable 0 t)
    hu.stronglyMeasurable.stronglyMeasurableAtFilter hu.continuousAt

end Primitive

end CompositionalNetwork.CLT
