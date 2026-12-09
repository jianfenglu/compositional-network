module

public import CompositionalNetwork.CLT.ActualAveragedMatrixGeometry
public import CompositionalNetwork.CLT.HilbertDepthKernel

/-! Actual state and transpose coefficient (A) in (43), on both original data spaces. -/

public section
namespace CompositionalNetwork.CLT

open Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

omit [CompleteSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [CompleteSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] in
theorem lipschitz_jointStatePartial {φ : Z → Θ → Z} (K : ℝ≥0)
    (hReg : ContinuumResidualRegularity φ K) :
    LipschitzWith (2 * K) (Function.uncurry (continuumStatePartial φ)) := by
  apply LipschitzWith.of_dist_le_mul (f := Function.uncurry (continuumStatePartial φ))
  intro a b
  rw [dist_eq_norm (Function.uncurry (continuumStatePartial φ) a), dist_eq_norm a]
  change ‖continuumStatePartial φ a.1 a.2 - continuumStatePartial φ b.1 b.2‖ ≤ _
  calc
    _ ≤ ‖continuumStatePartial φ a.1 a.2 - continuumStatePartial φ b.1 a.2‖ +
        ‖continuumStatePartial φ b.1 a.2 - continuumStatePartial φ b.1 b.2‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le
        (continuumStatePartial φ a.1 a.2 - continuumStatePartial φ b.1 a.2)
        (continuumStatePartial φ b.1 a.2 - continuumStatePartial φ b.1 b.2)
    _ ≤ (K : ℝ) * ‖a.1 - b.1‖ + (K : ℝ) * ‖a.2 - b.2‖ :=
      add_le_add ((hReg.statePartial_state_lipschitz a.2).norm_sub_le a.1 b.1)
        ((hReg.statePartial_parameter_lipschitz b.1).norm_sub_le a.2 b.2)
    _ ≤ (K : ℝ) * ‖a - b‖ + (K : ℝ) * ‖a - b‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le (a - b)) K.coe_nonneg)
        (mul_le_mul_of_nonneg_left (norm_snd_le (a - b)) K.coe_nonneg)
    _ = _ := by push_cast; ring

set_option maxHeartbeats 1000000 in
theorem exists_actual_stateJacobianCoefficients
    {T : ℝ} (hT : 0 ≤ T) {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀] (hMom : InitialPathMoment μ₀)
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (K : ℝ≥0) (hReg : ContinuumResidualRegularity φ K)
    (G : ℝ → Depth → Θ → Θ) (Bg Cg : ℝ≥0)
    (hGS : ∀ (t : Icc (0 : ℝ) T) (r s : Depth) (a b : Θ),
      ‖G t r a - G t s b‖ ≤ (‖a - b‖ + |(r : ℝ) - s|) * (Cg : ℝ))
    (hGT : ∀ (t u : Icc (0 : ℝ) T) (s : Depth) (a : Θ),
      ‖G t s a - G u s a‖ ≤ (Bg : ℝ) * |(t : ℝ) - u|)
    (hLaw : ∀ (t : Icc (0 : ℝ) T) (s : Depth),
      depthMarginal (μ t) s = Measure.map (G t s) (depthMarginal μ₀ s)) :
    ∃ (A : ResponsePath T (DepthResponse (Lp Z 2 (ρ.map Prod.fst) →L[ℝ] Lp Z 2 (ρ.map Prod.fst))))
      (Aadj : ResponsePath T (DepthResponse (Lp Z 2 ρ →L[ℝ] Lp Z 2 ρ))) (D : ℝ≥0),
      (∀ t s (g : Lp Z 2 (ρ.map Prod.fst)), A t s g =ᵐ[ρ.map Prod.fst] fun x =>
        averagedStateJacobian φ (μ t) s (z t s x) (g x)) ∧
      (∀ t s (v : Lp Z 2 ρ), Aadj t s v =ᵐ[ρ] fun xy =>
        (averagedStateJacobian φ (μ t) s (z t s xy.1)).adjoint (v xy)) ∧
      HilbertDepthBounds A (K : ℝ) D ∧ HilbertDepthBounds Aadj (K : ℝ) D := by
  let R (t : Icc (0 : ℝ) T) (s : Depth) (x : X) :=
    averagedStateJacobian φ (μ t) s (z t s x)
  obtain ⟨hRn, hRc, Ds, Dt, hRs, hRt⟩ :=
    actual_averageMatrix_geometry hT hρ hMom h K hReg (Function.uncurry (continuumStatePartial φ))
      (2 * K) (lipschitz_jointStatePartial K hReg) (fun a => hReg.state_bound a.1 a.2)
      G Bg Cg hGS hGT hLaw
  have hMeas (t : Icc (0 : ℝ) T) (s : Depth) : AEStronglyMeasurable (R t s) (ρ.map Prod.fst) :=
    (hRc t s).aestronglyMeasurable
  obtain ⟨A, hA, hAn, hAt⟩ := exists_hilbertDepthKernel (ρ.map Prod.fst) R hMeas K.coe_nonneg
    (fun t s => Eventually.of_forall (hRn t s)) Ds Dt hRs (fun t u s => Eventually.of_forall (hRt t u s))
  let Rₐ (t : Icc (0 : ℝ) T) (s : Depth) (xy : X × Z) := (R t s xy.1).adjoint
  have hMeasₐ (t : Icc (0 : ℝ) T) (s : Depth) : AEStronglyMeasurable (Rₐ t s) ρ :=
    (ContinuousLinearMap.adjoint.continuous.comp ((hRc t s).comp continuous_fst)).aestronglyMeasurable
  have hRnₐ (t : Icc (0 : ℝ) T) (s : Depth) : ∀ᵐ xy ∂ρ, ‖Rₐ t s xy‖ ≤ (K : ℝ) :=
    Eventually.of_forall fun xy => by
      dsimp [Rₐ]
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact hRn t s xy.1
  have hRsₐ (t : Icc (0 : ℝ) T) (r s : Depth) :
      ∀ᵐ xy ∂ρ, ‖Rₐ t r xy - Rₐ t s xy‖ ≤ (Ds : ℝ) * |(r : ℝ) - s| := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (hRs t r s)] with xy hx
    dsimp [Rₐ]
    rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
    exact hx
  have hRtₐ (t u : Icc (0 : ℝ) T) (s : Depth) :
      ∀ᵐ xy ∂ρ, ‖Rₐ t s xy - Rₐ u s xy‖ ≤ (Dt : ℝ) * |(t : ℝ) - u| :=
    Eventually.of_forall fun xy => by
      dsimp [Rₐ]
      rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
      exact hRt t u s xy.1
  obtain ⟨Aadj, hAadj, hAadjn, hAadjt⟩ := exists_hilbertDepthKernel ρ Rₐ hMeasₐ K.coe_nonneg hRnₐ Ds Dt hRsₐ hRtₐ
  exact ⟨A, Aadj, Dt, hA, hAadj, ⟨hAn, hAt⟩, ⟨hAadjn, hAadjt⟩⟩

end CompositionalNetwork.CLT
