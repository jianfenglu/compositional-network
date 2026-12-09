import CompositionalNetwork.CLT.DiscreteSamplingCovariance
import CompositionalNetwork.CLT.DyadicGridChaining
import Mathlib.Topology.ContinuousMap.Compact

/-! The true piecewise affine forcing as a path-valued map. -/
namespace CompositionalNetwork
open Set MeasureTheory
open scoped NNReal

/-- Normalize the training-time coordinate without excluding a zero horizon. -/
def samplingPhysicalTime {T : ℝ} (hT : 0 ≤ T) (x : unitInterval) : Icc (0:ℝ) T :=
  ⟨T*(x:ℝ), mul_nonneg hT x.property.1, mul_le_of_le_one_right hT x.property.2⟩

theorem continuous_samplingPhysicalTime {T : ℝ} (hT : 0 ≤ T) :
    Continuous (samplingPhysicalTime hT) :=
  (continuous_const.mul continuous_subtype_val).subtype_mk _

theorem abs_sub_samplingPhysicalTime {T : ℝ} (hT : 0 ≤ T) (x y : unitInterval) :
    |(samplingPhysicalTime hT x:ℝ)-(samplingPhysicalTime hT y:ℝ)| = T*dist x y := by
  change |T*(x:ℝ)-T*(y:ℝ)| = T*|(x:ℝ)-(y:ℝ)|
  rw [← mul_sub, abs_mul, abs_of_nonneg hT]

variable {Θ H : Type*} [NormedAddCommGroup Θ]
variable [NormedAddCommGroup H]

/-- A joint time/depth/label modulus implies the continuity required by the
path-space map. No continuity of the random labels themselves is assumed. -/
theorem continuous_samplingProfile_of_modulus {T : ℝ}
    (F : Icc (0:ℝ) T → Depth → Θ → H) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ t u : Icc (0:ℝ) T, ∀ s r : Depth, ∀ a b,
      ‖F t s a-F u r b‖ ≤ C*(|(t:ℝ)-(u:ℝ)| + |(s:ℝ)-(r:ℝ)|+dist a b)) :
    Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2) := by
  apply (LipschitzWith.of_dist_le_mul (K := ⟨3*C, by positivity⟩) ?_).continuous
  intro x y
  rw [dist_eq_norm]
  apply (hLip _ _ _ _ _ _).trans
  have ht : |(x.1.1:ℝ)-(y.1.1:ℝ)| ≤ dist x y := by
    change dist x.1.1 y.1.1 ≤ dist x y
    rw [Prod.dist_eq, Prod.dist_eq]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hs : |(x.1.2:ℝ)-(y.1.2:ℝ)| ≤ dist x y := by
    change dist x.1.2 y.1.2 ≤ dist x y
    rw [Prod.dist_eq, Prod.dist_eq]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have ha : dist x.2 y.2 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_right _ _
  calc
    _ ≤ C*(3*dist x y) := mul_le_mul_of_nonneg_left (by linarith) hC
    _ = _ := by change _ = (3*C)*dist x y; ring

variable [InnerProductSpace ℝ H]

theorem continuous_initializedSamplingReadout {T : ℝ} (hT : 0 ≤ T) (L : ℕ+)
    (F : Icc (0:ℝ) T → Depth → Θ → H)
    (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2)) :
    Continuous (fun z : (Fin L → Θ) × SamplingSquare =>
      initializedSamplingField L F (samplingPhysicalTime hT z.2.1) z.2.2 z.1) := by
  unfold initializedSamplingField finiteSamplingField
  apply Continuous.const_smul
  apply continuous_finset_sum
  intro i _
  refine ((continuous_forcingWeight L i).comp
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).smul ?_
  exact hF.comp ((((continuous_samplingPhysicalTime hT).comp
    (continuous_fst.comp continuous_snd)).prodMk (continuous_const (y:=layerDepth L i))).prodMk
      ((continuous_apply i).comp continuous_fst))

/-- The native random forcing on the normalized closed rectangle (39). -/
noncomputable def initializedSamplingPath {T : ℝ} (hT : 0 ≤ T) (L : ℕ+)
    (F : Icc (0:ℝ) T → Depth → Θ → H)
    (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    (a : Fin L → Θ) : C(SamplingSquare,H) where
  toFun x := initializedSamplingField L F (samplingPhysicalTime hT x.1) x.2 a
  continuous_toFun := (continuous_initializedSamplingReadout hT L F hF).comp
    (continuous_const.prodMk continuous_id)

theorem continuous_initializedSamplingPath {T : ℝ} (hT : 0 ≤ T) (L : ℕ+)
    (F : Icc (0:ℝ) T → Depth → Θ → H)
    (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2)) :
    Continuous (initializedSamplingPath hT L F hF) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_initializedSamplingReadout hT L F hF)

end CompositionalNetwork
