module

public import CompositionalNetwork.ContinuumLawUnique

@[expose] public section

/-!
# Same-label uniqueness without an assumed Banach-space derivative

An evaluated characteristic difference with a common initial label and
velocity bounded by its true supremum-norm discrepancy is zero. This
comparison works without asking the vector residual to have a uniform
time derivative or even a Bochner primitive in the supremum norm.
-/

namespace CompositionalNetwork

open Set MeasureTheory
open scoped BoundedContinuousFunction Topology

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {A : Type*} [TopologicalSpace A] [Nonempty A]

/-- The deterministic same-label closure: absolute velocities can be
bounded just to obtain Lipschitz continuity of the supremum discrepancy.
The estimate that forces uniqueness is the exact coupled relative one. -/
theorem boundedContinuous_eq_zero_of_eval_deriv_le_on_index
    {T B L : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (u : ℝ → (A →ᵇ P)) (du : ℝ → A → P) (h₀ : u 0 = 0)
    (hD : ∀ t ∈ Icc (0 : ℝ) T, ∀ a,
      HasDerivWithinAt (fun r => u r a) (du t a) (Icc 0 T) t)
    (hAbs : ∀ t ∈ Icc (0 : ℝ) T, ∀ a, ‖du t a‖ ≤ B)
    (hRel : ∀ t ∈ Icc (0 : ℝ) T, ∀ a, ‖du t a‖ ≤ L * ‖u t‖) :
    ∀ t ∈ Icc (0 : ℝ) T, u t = 0 := by
  have hOrdered (t s : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (hs : s ∈ Icc (0 : ℝ) T) (h : t ≤ s) :
      ‖u s - u t‖ ≤ B * (s - t) := by
    apply (BoundedContinuousFunction.norm_le (mul_nonneg hB (sub_nonneg.mpr h))).mpr
    intro a
    have hsub : Icc t s ⊆ Icc (0 : ℝ) T := fun r hr => ⟨ht.1.trans hr.1, hr.2.trans hs.2⟩
    exact norm_image_sub_le_of_norm_deriv_le_segment'
      (fun r hr => (hD r (hsub hr) a).mono hsub)
      (fun r hr => hAbs r (hsub (Ico_subset_Icc_self hr)) a) s ⟨h, le_rfl⟩
  have hUL : LipschitzOnWith ⟨B, hB⟩ u (Icc (0 : ℝ) T) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro r hr s hs
    simp only [dist_eq_norm, Real.norm_eq_abs]
    rcases le_total r s with hrs | hsr
    · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hrs), neg_sub]
      exact hOrdered r s hr hs hrs
    · rw [abs_of_nonneg (sub_nonneg.mpr hsr)]
      exact hOrdered s r hs hr hsr
  let f (r : ℝ) := L * ‖u (continuumTimeClamp hT r)‖
  let M (t : ℝ) := ∫ r in 0..t, f r
  have hco (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : f t = L * ‖u t‖ := by
    rw [show f t = L * ‖u (continuumTimeClamp hT t)‖ from rfl, coe_continuumTimeClamp hT ht]
  have hUcont : Continuous (fun t : Icc (0 : ℝ) T => u t) :=
    continuousOn_iff_continuous_restrict.mp hUL.continuousOn
  have hf : Continuous f := continuous_const.mul ((hUcont.comp (continuous_continuumTimeClamp hT)).norm)
  have hMd (t : ℝ) : HasDerivAt M (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hM₀ : M 0 = 0 := intervalIntegral.integral_same
  have hPoint (a : A) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ‖u t a‖ ≤ M t := by
    apply image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun r hr => (hD r hr a).continuousWithinAt)
      (fun r hr => (hD r (Ico_subset_Icc_self hr) a).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hr))
      (by simp [h₀, hM₀]) hMd ?_ ht
    intro r hr
    rw [hco r (Ico_subset_Icc_self hr)]
    exact hRel r (Ico_subset_Icc_self hr) a
  have hNorm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ‖u t‖ ≤ M t :=
    BoundedContinuousFunction.norm_le_of_nonempty.mpr fun a => hPoint a t ht
  have hMn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : 0 ≤ M t := (norm_nonneg _).trans (hNorm t ht)
  intro t ht
  have hGr := norm_le_gronwallBound_of_norm_deriv_right_le (K := L) (ε := 0) (δ := 0)
    (fun s _ => (hMd s).continuousAt.continuousWithinAt)
    (fun s _ => (hMd s).hasDerivWithinAt) (by simp [hM₀]) ?_ t ht
  · rw [gronwallBound_ε0_δ0, Real.norm_eq_abs, abs_of_nonneg (hMn t ht)] at hGr
    exact norm_le_zero_iff.mp ((hNorm t ht).trans hGr)
  · intro s hs
    have hsi := Ico_subset_Icc_self hs
    rw [hco s hsi, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hL (norm_nonneg _)),
      Real.norm_eq_abs, abs_of_nonneg (hMn s hsi), add_zero]
    exact mul_le_mul_of_nonneg_left (hNorm s hsi) hL



/-- No topology, measurability or continuity of the label family is needed for
the deterministic closure. Only a common label set is used. -/
theorem same_label_zero_of_deriv_control {A : Type*} [Nonempty A] {T B L : ℝ}
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (u du : ℝ → A → P) (h₀ : ∀ a, u 0 a = 0)
    (hD : ∀ t ∈ Icc (0 : ℝ) T, ∀ a,
      HasDerivWithinAt (fun r => u r a) (du t a) (Icc 0 T) t)
    (hAbs : ∀ t ∈ Icc (0 : ℝ) T, ∀ a, ‖du t a‖ ≤ B)
    (hRel : ∀ t ∈ Icc (0 : ℝ) T, ∀ δ : ℝ, 0 ≤ δ →
      (∀ a, ‖u t a‖ ≤ δ) → ∀ a, ‖du t a‖ ≤ L * δ) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ a, u t a = 0 := by
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := discreteTopology_bot A
  have hBound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (a : A) : ‖u t a‖ ≤ B * T := by
    have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := fun r hr => ⟨hr.1, hr.2.trans ht.2⟩
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun r hr => (hD r (hsub hr) a).mono hsub)
      (fun r hr => hAbs r (hsub (Ico_subset_Icc_self hr)) a) t ⟨ht.1, le_rfl⟩
    rw [h₀ a, sub_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left ht.2 hB)
  let v (t : ℝ) : A →ᵇ P := if ht : t ∈ Icc (0 : ℝ) T then
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (u t) (B * T) (hBound t ht)
    else 0
  have hv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (a : A) : v t a = u t a := by
    rw [show v t = _ from dif_pos ht]
    rfl
  have hv₀ : v 0 = 0 := by
    ext a
    rw [hv 0 ⟨le_rfl,hT⟩ a, h₀ a]
    rfl
  have hvD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (a : A) :
      HasDerivWithinAt (fun r => v r a) (du t a) (Icc 0 T) t :=
    (hD t ht a).congr (fun r hr => hv r hr a) (hv t ht a)
  have hz := boundedContinuous_eq_zero_of_eval_deriv_le_on_index hT hB hL v du hv₀ hvD hAbs
    (fun t ht => hRel t ht ‖v t‖ (norm_nonneg _) fun a =>
      (hv t ht a) ▸ (v t).norm_coe_le_norm a)
  intro t ht a
  simpa only [hv t ht a] using congrArg (fun f : A →ᵇ P => f a) (hz t ht)


section Actual
open Filter
open scoped NNReal

variable {X Z Θ Ω : Type*} [MeasurableSpace Ω]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
variable [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
variable [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

/-- Native path-law candidate on an arbitrary probability space and a finite horizon,
with one common full-measure set for all the characteristic equations. -/
structure FiniteAEContinuumPathLawSolution (T : ℝ) (ν : Measure Ω)
    (ρ : Measure (X × Z)) (V : X →L[ℝ] Z) (φ : Z → Θ → Z)
    (μ₀ : Measure (ParameterPath Θ)) (μ : ℝ → Measure (ParameterPath Θ))
    (θ : ℝ → Ω → ParameterPath Θ) (z : ℝ → ℝ → X → Z)
    (p : ℝ → ℝ → X → Z → Z) : Prop where
  initial : μ 0 = μ₀
  measurablePath : ∀ t ∈ Icc (0 : ℝ) T, Measurable (θ t)
  law : ∀ t ∈ Icc (0 : ℝ) T, μ t = ν.map (θ t)
  forward : ∀ t ∈ Icc (0 : ℝ) T, ContinuumForward V φ (μ t) (z t)
  adjoint : ∀ t ∈ Icc (0 : ℝ) T, ContinuumAdjoint φ (μ t) (z t) (p t)
  velocityContinuous : ∀ t ∈ Icc (0 : ℝ) T, ∀ γ : ParameterPath Θ,
    Continuous (fun s => continuumCoordinateVelocity ρ φ (z t) (p t) s (γ s))
  characteristic : ∀ᵐ ω ∂ν, ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
    HasDerivWithinAt (fun u => θ u ω)
      ⟨fun s => continuumCoordinateVelocity ρ φ (z t) (p t) s (θ t ω s),
        velocityContinuous t ht (θ t ω)⟩ (Icc 0 T) t

/-- On each finite horizon, an arbitrary measurable-space a.e. solution agrees
with the canonical flow evaluated at its own initial labels. -/
theorem finite_continuumPathLaw_unique_ae
    (ρ : Measure (X × Z)) [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {T : ℝ} (hT : 0 ≤ T)
    {μ₁ μ₂ : ℝ → Measure (ParameterPath Θ)}
    {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ} {θ : ℝ → Ω → ParameterPath Θ}
    {z₁ z₂ : ℝ → ℝ → X → Z} {p₁ p₂ : ℝ → ℝ → X → Z → Z}
    (h₁ : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ₁ Ψ z₁ p₁)
    (h₂ : FiniteAEContinuumPathLawSolution T ν ρ V φ μ₀ μ₂ θ z₂ p₂)
    (K : ℝ≥0) (hReg : ContinuumResidualRegularity φ K) :
    (∀ᵐ ω ∂ν, ∀ t ∈ Icc (0 : ℝ) T, Ψ t (θ 0 ω) = θ t ω) ∧
      EqOn μ₁ μ₂ (Icc 0 T) := by
  obtain ⟨ME, hEnvelope⟩ := exists_fixedProfile_common_adjoint_envelope ρ hρ V K
  let M : ℝ := ME
  let Cq := (K : ℝ) * Real.exp (K + 1)
  let Cp := (Cq + (K : ℝ) * (Cq + 1) * M) * Real.exp (K + 1)
  let B := (K : ℝ) * M
  let L := (K : ℝ) * (Cp + Cq * M)
  have hM : 0 ≤ M := ME.coe_nonneg
  have hB : 0 ≤ B := mul_nonneg K.coe_nonneg hM
  have hL : 0 ≤ L := by dsimp [L, Cp, Cq]; positivity
  have hMeas0 : Measurable (θ 0) := h₂.measurablePath 0 ⟨le_rfl, hT⟩
  let a (t : ℝ) (ω : Ω) := Ψ t (θ 0 ω)
  have ha (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : Measurable (a t) :=
    (h₁.continuous_label ⟨t, ht⟩).measurable.comp hMeas0
  have hμ₀ : μ₀ = ν.map (θ 0) := h₂.initial.symm.trans (h₂.law 0 ⟨le_rfl, hT⟩)
  have lawA (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : μ₁ t = ν.map (a t) := by
    rw [h₁.law t ht, hμ₀, Measure.map_map (h₁.continuous_label ⟨t, ht⟩).measurable hMeas0]
    rfl
  have hBounds₂ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      (∀ (s : Depth) x, ‖z₂ t s x‖ ≤ ‖V x‖ * Real.exp ((K : ℝ) * s)) ∧
      (∀ (s : Depth) x y, ‖p₂ t s x y‖ ≤ ‖z₂ t 1 x - y‖ * Real.exp ((K : ℝ) * (1 - s))) := by
    haveI : IsProbabilityMeasure (μ₂ t) := by
      rw [h₂.law t ht]
      exact Measure.isProbabilityMeasure_map (h₂.measurablePath t ht).aemeasurable
    have hs := hReg.smooth.of_le (show (1 : WithTop ℕ∞) ≤ 2 by decide)
    obtain ⟨q, _, hq, hqU⟩ :=
      fixedProfile_forward_exists_unique φ hs (μ₂ t) K hReg.state_bound hReg.zero V
    obtain ⟨p, _, hp, hpU⟩ :=
      fixedProfile_adjoint_exists_unique φ hs (μ₂ t) K hReg.state_bound (h₂.forward t ht)
    exact ⟨fun s x => (hqU _ (h₂.forward t ht) s x) ▸ hq s x,
      fun s x y => (hpU _ (h₂.adjoint t ht) s x y) ▸ hp s x y⟩
  have controls₁ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) := by
    letI : IsProbabilityMeasure (μ₁ t) := h₁.isProbabilityMeasure ⟨t, ht⟩
    obtain ⟨hZ, hP⟩ := finiteSolution_profile_bounds h₁ K hReg t ht
    exact continuumVelocity_profile_controls (ρ := ρ) (μ₁ t) φ K hReg.state_lipschitz
      hReg.parameter_lipschitz hReg.zero hReg.statePartial_state_lipschitz
      hReg.statePartial_parameter_lipschitz hReg.state_bound hReg.parameterPartial_continuous
      hReg.parameter_bound hReg.norm_parameterPartial_sub_le
      (h₁.forward t ht) (h₁.adjoint t ht) hP (hEnvelope _ _ hZ hP)
  have controls₂ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) := by
    haveI : IsProbabilityMeasure (μ₂ t) := by
      rw [h₂.law t ht]
      exact Measure.isProbabilityMeasure_map (h₂.measurablePath t ht).aemeasurable
    obtain ⟨hZ, hP⟩ := hBounds₂ t ht
    exact continuumVelocity_profile_controls (ρ := ρ) (μ₂ t) φ K hReg.state_lipschitz
      hReg.parameter_lipschitz hReg.zero hReg.statePartial_state_lipschitz
      hReg.statePartial_parameter_lipschitz hReg.state_bound hReg.parameterPartial_continuous
      hReg.parameter_bound hReg.norm_parameterPartial_sub_le
      (h₂.forward t ht) (h₂.adjoint t ht) hP (hEnvelope _ _ hZ hP)
  let G := { ω : Ω | ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
    HasDerivWithinAt (fun u => θ u ω)
      (⟨fun s => continuumCoordinateVelocity ρ φ (z₂ t) (p₂ t) s (θ t ω s),
        h₂.velocityContinuous t ht (θ t ω)⟩ : ParameterPath Θ) (Icc 0 T) t }
  have hG : ∀ᵐ ω ∂ν, ω ∈ G := h₂.characteristic
  letI : Nonempty G := by obtain ⟨ω, hω⟩ := hG.exists; exact ⟨⟨ω, hω⟩⟩
  let u (t : ℝ) (ω : G) := a t ω.1 - θ t ω.1
  let du (t : ℝ) (ω : G) : ParameterPath Θ := if ht : t ∈ Icc (0 : ℝ) T then
    (⟨fun s => continuumCoordinateVelocity ρ φ (z₁ t) (p₁ t) s (a t ω.1 s),
        h₁.velocityContinuous t ht (a t ω.1)⟩ : ParameterPath Θ) -
      ⟨fun s => continuumCoordinateVelocity ρ φ (z₂ t) (p₂ t) s (θ t ω.1 s),
        h₂.velocityContinuous t ht (θ t ω.1)⟩ else 0
  have hdu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (ω : G) (s : Depth) :
      du t ω s = continuumCoordinateVelocity ρ φ (z₁ t) (p₁ t) s (a t ω.1 s) -
        continuumCoordinateVelocity ρ φ (z₂ t) (p₂ t) s (θ t ω.1 s) := by
    rw [show du t ω = _ from dif_pos ht]
    rfl
  have hZero (ω : G) : u 0 ω = 0 := by dsimp [u, a]; rw [h₁.init, sub_self]
  have hDeriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (ω : G) :
      HasDerivWithinAt (fun r => u r ω) (du t ω) (Icc 0 T) t := by
    rw [show du t ω = _ from dif_pos ht]
    exact (h₁.characteristic t ht (θ 0 ω.1)).sub
      (ω.2 t ht)
  have hAbsolute (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (ω : G) : ‖du t ω‖ ≤ B + B := by
    apply (ContinuousMap.norm_le _ (add_nonneg hB hB)).mpr
    intro s
    rw [hdu t ht ω s]
    exact (norm_sub_le _ _).trans (add_le_add ((controls₁ t ht).2.2.1 _ _) ((controls₂ t ht).2.2.1 _ _))
  have hRelative (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (δ : ℝ) (hδ : 0 ≤ δ)
      (hu : ∀ ω : G, ‖u t ω‖ ≤ δ) (ω : G) : ‖du t ω‖ ≤ (B + L) * δ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg (add_nonneg hB hL) hδ)).mpr
    intro s
    have hδp (r : Depth) : ∀ᵐ v ∂ν, ‖a t v r - θ t v r‖ ≤ δ := by
      filter_upwards [hG] with v hv
      exact (ContinuousMap.norm_coe_le_norm (a t v - θ t v) r).trans (hu ⟨v, hv⟩)
    obtain ⟨hZ₁, hP₁⟩ := finiteSolution_profile_bounds h₁ K hReg t ht
    obtain ⟨hZ₂, hP₂⟩ := hBounds₂ t ht
    have hSame := continuumCoordinateVelocity_coupled_stability ρ ν (a t) (θ t)
      (ha t ht) (h₂.measurablePath t ht)
      K hReg.state_lipschitz hReg.parameter_lipschitz hReg.zero
      hReg.statePartial_state_lipschitz hReg.statePartial_parameter_lipschitz hReg.state_bound
      hReg.parameterPartial_state_lipschitz hReg.parameter_bound hδ hM hδp
      ((lawA t ht) ▸ h₁.forward t ht) ((h₂.law t ht) ▸ h₂.forward t ht)
      ((lawA t ht) ▸ h₁.adjoint t ht) ((h₂.law t ht) ▸ h₂.adjoint t ht)
      hP₁ hP₂ (hEnvelope _ _ hZ₁ hP₁) (hEnvelope _ _ hZ₂ hP₂) s (θ t ω.1 s)
    rw [hdu t ht ω s]
    calc
      _ ≤ ‖continuumCoordinateVelocity ρ φ (z₁ t) (p₁ t) s (a t ω.1 s) -
          continuumCoordinateVelocity ρ φ (z₁ t) (p₁ t) s (θ t ω.1 s)‖ +
          ‖continuumCoordinateVelocity ρ φ (z₁ t) (p₁ t) s (θ t ω.1 s) -
          continuumCoordinateVelocity ρ φ (z₂ t) (p₂ t) s (θ t ω.1 s)‖ := by
        simp only [← dist_eq_norm]; exact dist_triangle _ _ _
      _ ≤ B * ‖a t ω.1 s - θ t ω.1 s‖ + L * δ :=
        add_le_add ((controls₁ t ht).2.2.2 _ _ _) hSame
      _ ≤ (B + L) * δ := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left
          ((ContinuousMap.norm_coe_le_norm (u t ω) s).trans (hu ω)) hB) le_rfl
  have hz := same_label_zero_of_deriv_control hT (add_nonneg hB hB) (add_nonneg hB hL)
    u du hZero hDeriv hAbsolute hRelative
  have heq : ∀ᵐ ω ∂ν, ∀ t ∈ Icc (0 : ℝ) T, a t ω = θ t ω := by
    filter_upwards [hG] with ω hω
    exact fun t ht => sub_eq_zero.mp (hz t ht ⟨ω, hω⟩)
  refine ⟨heq, ?_⟩
  intro t ht
  rw [lawA t ht, h₂.law t ht]
  apply Measure.map_congr
  exact heq.mono (fun ω hω => hω t ht)


omit [BorelSpace X] [SecondCountableTopology X]
  [BorelSpace Z] [SecondCountableTopology Z] [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] in
/-- The canonical path flow lifts to any measurable space carrying the
initial law, with all-time derivatives at every lifted label. -/
theorem FiniteContinuumPathLawSolution.lift_ae
    {T : ℝ} {ρ : Measure (X × Z)} {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {ν : Measure Ω} {μ₀ : Measure (ParameterPath Θ)}
    {μ : ℝ → Measure (ParameterPath Θ)}
    {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (a : Ω → ParameterPath Θ) (ha : Measurable a) (hLaw : ν.map a = μ₀) :
    FiniteAEContinuumPathLawSolution T ν ρ V φ μ₀ μ (fun t ω => Ψ t (a ω)) z p := by
  refine ⟨h.initialLaw, ?_, ?_, h.forward, h.adjoint, h.velocityContinuous, ?_⟩
  · intro t ht
    exact (h.continuous_label ⟨t, ht⟩).measurable.comp ha
  · intro t ht
    rw [h.law t ht, ← hLaw, Measure.map_map (h.continuous_label ⟨t, ht⟩).measurable ha]
    rfl
  · exact Eventually.of_forall fun ω t ht => h.characteristic t ht (a ω)

end Actual
end CompositionalNetwork
