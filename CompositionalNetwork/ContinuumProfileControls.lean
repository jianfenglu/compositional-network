module

public import CompositionalNetwork.ProfileStability
public import CompositionalNetwork.ContinuumVelocityContinuous

@[expose] public section

/-!
# Exact velocity control for solved fixed-law profiles

The bounded data law and solved depth equations give a common adjoint
envelope, measurable Bochner data integrands, and bounded continuous
original coordinate velocities.
-/

namespace CompositionalNetwork
open MeasureTheory Set Filter
open scoped NNReal

variable {X Z Θ : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [MeasurableSpace X] [BorelSpace X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
variable [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
variable [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ]

set_option maxHeartbeats 300000 in
/-- The same measurable adjoint envelope controls all depth velocities.
For the paper the data envelope follows from compact support. -/
theorem continuumVelocity_profile_controls
    (μ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ]
    {V : X →L[ℝ] Z} (φ : Z → Θ → Z) (K : ℝ≥0)
    (hFs : ∀ u, LipschitzWith K (fun x => φ x u))
    (hFt : ∀ x, LipschitzWith K (φ x)) (hZero : ∀ u, φ 0 u = 0)
    (hJs : ∀ u, LipschitzWith K (fun x => fderiv ℝ (fun w => φ w u) x))
    (hJt : ∀ x, LipschitzWith K (fun u => fderiv ℝ (fun w => φ w u) x))
    (hJbound : ∀ x u, ‖fderiv ℝ (fun w => φ w u) x‖ ≤ (K : ℝ))
    (hPjcont : Continuous (fun a : Z × Θ => fderiv ℝ (φ a.1) a.2))
    (hPjbound : ∀ x u, ‖fderiv ℝ (φ x) u‖ ≤ (K : ℝ))
    (hPjLip : ∀ x y a b, ‖fderiv ℝ (φ x) a - fderiv ℝ (φ y) b‖ ≤
      (K : ℝ) * (‖x - y‖ + ‖a - b‖))
    {z : ℝ → X → Z} {p : ℝ → X → Z → Z}
    (hz : ContinuumForward V φ μ z) (hp : ContinuumAdjoint φ μ z p)
    (hP : ∀ (s : Depth) x y, ‖p s x y‖ ≤ ‖z 1 x - y‖ * Real.exp ((K : ℝ) * (1 - s)))
    {M : ℝ}
    (hPc : ∀ᵐ xy : X × Z ∂ρ, ∀ s : Depth, ‖p s xy.1 xy.2‖ ≤ M) :
    (∀ (s : Depth) (a : Θ), AEStronglyMeasurable
      (fun xy : X × Z => (fderiv ℝ (φ (z s xy.1)) a).adjoint (p s xy.1 xy.2)) ρ) ∧
    (∀ γ : ParameterPath Θ,
      Continuous (fun s => continuumCoordinateVelocity ρ φ z p s (γ s))) ∧
    (∀ s a, ‖continuumCoordinateVelocity ρ φ z p s a‖ ≤ (K : ℝ) * M) ∧
    (∀ s a b, ‖continuumCoordinateVelocity ρ φ z p s a -
      continuumCoordinateVelocity ρ φ z p s b‖ ≤ ((K : ℝ) * M) * ‖a - b‖) := by
  have hzdata (s : Depth) : Continuous (fun xy : X × Z => z s xy.1) :=
    (continuumForward_continuous_data μ K hFs hFt hZero hz s).comp continuous_fst
  have hpdata (s : Depth) : Continuous (fun xy : X × Z => p s xy.1 xy.2) :=
    continuumAdjoint_continuous_data μ K hFs hFt hZero hJs hJt hJbound hz hp hP s
  have hMeas (s : Depth) (a : Θ) : AEStronglyMeasurable
      (fun xy : X × Z => (fderiv ℝ (φ (z s xy.1)) a).adjoint (p s xy.1 xy.2)) ρ :=
    (((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Θ) (F := Z)).continuous.comp
      (hPjcont.comp ((hzdata s).prodMk continuous_const))).clm_apply
      (hpdata s)).aestronglyMeasurable
  have hDepthZ (x : X) : Continuous (fun s : Depth => z s x) := by
    have H : ContinuousOn (fun t : ℝ => z t x) unitInterval := fun t ht =>
      (hz.2 ⟨t, ht⟩ x).continuousWithinAt
    exact continuousOn_iff_continuous_restrict.mp H
  have hDepthP (x : X) (y : Z) : Continuous (fun s : Depth => p s x y) := by
    have H : ContinuousOn (fun t : ℝ => p t x y) unitInterval := fun t ht =>
      (hp.2 ⟨t, ht⟩ x y).continuousWithinAt
    exact continuousOn_iff_continuous_restrict.mp H
  have hField : Continuous (fun w : Depth × Θ =>
      continuumCoordinateVelocity ρ φ z p w.1 w.2) :=
    continuous_continuumCoordinateVelocity_of_profiles (ρ := ρ) φ z p hPjcont
      hDepthZ hDepthP hPjbound hMeas hPc K.coe_nonneg
  have hRestrict (γ : ParameterPath Θ) :
      Continuous (fun s : Depth => continuumCoordinateVelocity ρ φ z p s (γ s)) := by
    let g : Depth → Depth × Θ := fun s => (s, γ s)
    have hg : Continuous g := continuous_id.prodMk γ.continuous
    have hfg : Continuous ((fun w : Depth × Θ =>
        continuumCoordinateVelocity ρ φ z p w.1 w.2) ∘ g) := hField.comp hg
    simpa only [g, Function.comp_apply] using hfg
  have hPa (s : Depth) : ∀ᵐ xy ∂ρ, ‖p s xy.1 xy.2‖ ≤ M :=
    hPc.mono fun _ h => h s
  constructor
  · exact hMeas
  constructor
  · exact hRestrict
  constructor
  · intro s a
    exact norm_continuumCoordinateVelocity_le (ρ := ρ) φ z p K.coe_nonneg hPjbound s a (hPa s)
  · intro s a b
    have h := norm_continuumCoordinateVelocity_sub_le (ρ := ρ) φ z p K.coe_nonneg K.coe_nonneg
      hPjbound hPjLip hMeas hPa s s
      (Kz := 0) (Kp := 0) (Eventually.of_forall (fun _ => by simp))
      (Eventually.of_forall (fun _ => by simp)) a b
    simpa only [sub_self, abs_zero, mul_zero, add_zero, mul_comm M (K : ℝ)] using h

end CompositionalNetwork
