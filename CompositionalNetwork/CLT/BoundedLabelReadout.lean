module

public import CompositionalNetwork.CLT.PointwiseResponse
public import CompositionalNetwork.CLT.L2Kernel

/-! The bounded pointwise realizations of physical M/F. Depth evaluation
need only be continuous for each fixed input profile; it is not falsely
assumed to vary continuously in the operator norm. -/

public section
namespace CompositionalNetwork.CLT

open Set MeasureTheory Filter
open scoped ENNReal

variable {X U E F : Type*} [TopologicalSpace X]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [TopologicalSpace X] in
private theorem norm_readout_le (A : X → E →L[ℝ] F) (V : X → U →L[ℝ] E)
    {B N : ℝ} (hB : 0 ≤ B) (hA : ∀ x, ‖A x‖ ≤ B) (hV : ∀ x, ‖V x‖ ≤ N)
    (u : U) (x : X) : ‖A x (V x u)‖ ≤ B * N * ‖u‖ := by
  calc
    _ ≤ B * ‖V x u‖ := ((A x).le_opNorm (V x u)).trans
      (mul_le_mul_of_nonneg_right (hA x) (norm_nonneg _))
    _ ≤ B * (N * ‖u‖) := mul_le_mul_of_nonneg_left
      (((V x).le_opNorm u).trans (mul_le_mul_of_nonneg_right (hV x) (norm_nonneg _))) hB
    _ = _ := by ring

/-- Pointwise multiplication after evaluation, in the genuine bounded
continuous-function space on the unbounded label domain. -/
noncomputable def boundedLabelReadout (A : X → E →L[ℝ] F) (hc : Continuous A)
    {B : ℝ} (hB : 0 ≤ B) (hA : ∀ x, ‖A x‖ ≤ B)
    (V : X → U →L[ℝ] E) (hv : ∀ u, Continuous (fun x => V x u))
    {N : ℝ} (hN : 0 ≤ N) (hV : ∀ x, ‖V x‖ ≤ N) :
    U →L[ℝ] BoundedContinuousFunction X F :=
  let g (u : U) : BoundedContinuousFunction X F :=
    BoundedContinuousFunction.mkOfBound ⟨fun x => A x (V x u), hc.clm_apply (hv u)⟩
      (B * N * ‖u‖ + B * N * ‖u‖) (by
      intro x y
      change dist (A x (V x u)) (A y (V y u)) ≤ _
      rw [dist_eq_norm (A x (V x u))]
      exact (norm_sub_le _ _).trans (add_le_add (norm_readout_le A V hB hA hV u x)
        (norm_readout_le A V hB hA hV u y)))
  let L : U →ₗ[ℝ] BoundedContinuousFunction X F :=
    { toFun := g
      map_add' := fun u v => BoundedContinuousFunction.ext fun x => by
        change A x (V x (u + v)) = A x (V x u) + A x (V x v)
        rw [map_add, map_add]
      map_smul' := fun c u => BoundedContinuousFunction.ext fun x => by
        change A x (V x (c • u)) = c • A x (V x u)
        rw [map_smul, map_smul] }
  L.mkContinuous (B * N) (by
    intro u
    apply (BoundedContinuousFunction.norm_le (mul_nonneg (mul_nonneg hB hN) (norm_nonneg u))).mpr
    exact fun x => norm_readout_le A V hB hA hV u x)

theorem boundedLabelReadout_apply (A : X → E →L[ℝ] F) (hc : Continuous A)
    {B : ℝ} (hB : 0 ≤ B) (hA : ∀ x, ‖A x‖ ≤ B)
    (V : X → U →L[ℝ] E) (hv : ∀ u, Continuous (fun x => V x u))
    {N : ℝ} (hN : 0 ≤ N) (hV : ∀ x, ‖V x‖ ≤ N) (u : U) (x : X) :
    boundedLabelReadout A hc hB hA V hv hN hV u x = A x (V x u) := by
  unfold boundedLabelReadout
  rfl

theorem norm_boundedLabelReadout_sub_le (A A' : X → E →L[ℝ] F) (hc : Continuous A) (hc' : Continuous A')
    {B : ℝ} (hB : 0 ≤ B) (hA : ∀ x, ‖A x‖ ≤ B) (hA' : ∀ x, ‖A' x‖ ≤ B)
    (V : X → U →L[ℝ] E) (hv : ∀ u, Continuous (fun x => V x u))
    {N D : ℝ} (hN : 0 ≤ N) (hV : ∀ x, ‖V x‖ ≤ N) (hD : 0 ≤ D)
    (hDiff : ∀ x, ‖A x - A' x‖ ≤ D) :
    ‖boundedLabelReadout A hc hB hA V hv hN hV - boundedLabelReadout A' hc' hB hA' V hv hN hV‖ ≤ D * N := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hD hN)
  intro u
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (mul_nonneg hD hN) (norm_nonneg u))).mpr
  intro x
  simp only [ContinuousLinearMap.sub_apply, BoundedContinuousFunction.sub_apply, boundedLabelReadout_apply]
  change ‖(A x - A' x) (V x u)‖ ≤ _
  exact norm_readout_le (fun x => A x - A' x) V hD hDiff hV u x

section Hilbert

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

/-- The bounded and Hilbert parameter realizations agree under the genuine quotient. -/
theorem boundedLabelReadout_toL2
    (A : X → E →L[ℝ] F) (hc : Continuous A)
    {B : ℝ} (hB : 0 ≤ B) (hA : ∀ x, ‖A x‖ ≤ B)
    (u : BoundedContinuousFunction X E) :
    responseParameterToL2 μ
        (boundedLabelReadout A hc hB hA (BoundedContinuousFunction.evalCLM ℝ)
          (fun v => v.continuous) zero_le_one (fun x => by
            apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
            intro v
            simpa only [one_mul] using v.norm_coe_le_norm x) u) =
      l2Kernel A hc.aestronglyMeasurable hB (Eventually.of_forall hA) (responseParameterToL2 μ u) := by
  apply Lp.ext
  filter_upwards [
    responseParameterToL2_rep μ (boundedLabelReadout A hc hB hA (BoundedContinuousFunction.evalCLM ℝ)
       (fun v => v.continuous) zero_le_one (fun x => by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro v
        simpa only [one_mul] using v.norm_coe_le_norm x) u),
    l2Kernel_ae_apply A hc.aestronglyMeasurable hB (Eventually.of_forall hA) (responseParameterToL2 μ u),
    responseParameterToL2_rep μ u] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, boundedLabelReadout_apply]
  rfl

end Hilbert
end CompositionalNetwork.CLT
