module

public import CompositionalNetwork.ContinuumNarrow
public import CompositionalNetwork.ContinuumUniformUniqueness

@[expose] public section

/-! # Same-label uniqueness for exact finite continuum solutions -/

namespace CompositionalNetwork

open MeasureTheory Set
open scoped BoundedContinuousFunction

variable {X Z Θ : Type*} [MeasurableSpace X] [MeasurableSpace Z]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]

/-- Compare the exact path laws by the same initial label. The proof
uses the literal solution paths, with no assumed sup-norm ODE for either
competing input. The relative bound is required only along these two
actual laws. -/
theorem finiteContinuumPathLawSolution_eq_of_velocity_comparison
    {T : ℝ} {ρ : Measure (X × Z)} {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {μ₀ : Measure (ParameterPath Θ)}
    {μ₁ μ₂ : ℝ → Measure (ParameterPath Θ)}
    {Ψ₁ Ψ₂ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z₁ z₂ : ℝ → ℝ → X → Z} {p₁ p₂ : ℝ → ℝ → X → Z → Z}
    (h₁ : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ₁ Ψ₁ z₁ p₁)
    (h₂ : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ₂ Ψ₂ z₂ p₂)
    {B K : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hB₁ : ∀ t ∈ Icc (0 : ℝ) T, ∀ s a, ‖continuumCoordinateVelocity ρ φ (z₁ t) (p₁ t) s a‖ ≤ B)
    (hB₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ s a, ‖continuumCoordinateVelocity ρ φ (z₂ t) (p₂ t) s a‖ ≤ B)
    (hRel : ∀ t ∈ Icc (0 : ℝ) T, ∀ δ : ℝ, 0 ≤ δ →
      (∀ γ : ParameterPath Θ, ‖Ψ₁ t γ - Ψ₂ t γ‖ ≤ δ) →
      ∀ s a b, ‖continuumCoordinateVelocity ρ φ (z₁ t) (p₁ t) s a -
        continuumCoordinateVelocity ρ φ (z₂ t) (p₂ t) s b‖ ≤ K * (‖a - b‖ + δ)) :
    (∀ t ∈ Icc (0 : ℝ) T, ∀ γ, Ψ₁ t γ = Ψ₂ t γ) ∧ EqOn μ₁ μ₂ (Icc 0 T) := by
  let w₁ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (a : ParameterPath Θ) : ParameterPath Θ :=
    ⟨fun s => continuumCoordinateVelocity ρ φ (z₁ t) (p₁ t) s (a s), h₁.velocityContinuous t ht a⟩
  let w₂ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (a : ParameterPath Θ) : ParameterPath Θ :=
    ⟨fun s => continuumCoordinateVelocity ρ φ (z₂ t) (p₂ t) s (a s), h₂.velocityContinuous t ht a⟩
  let d := fun (t : ℝ) (a : ParameterPath Θ) => Ψ₁ t a - Ψ₂ t a
  let dd (t : ℝ) (a : ParameterPath Θ) : ParameterPath Θ :=
    if ht : t ∈ Icc (0 : ℝ) T then w₁ t ht (Ψ₁ t a) - w₂ t ht (Ψ₂ t a) else 0
  have hdd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (a : ParameterPath Θ) :
      dd t a = w₁ t ht (Ψ₁ t a) - w₂ t ht (Ψ₂ t a) := dif_pos ht
  have hD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (a : ParameterPath Θ) :
      HasDerivWithinAt (fun u => d u a) (dd t a) (Icc 0 T) t := by
    rw [hdd t ht]
    exact (h₁.characteristic t ht a).sub (h₂.characteristic t ht a)
  have hDabs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (a : ParameterPath Θ) :
      ‖dd t a‖ ≤ 2 * B := by
    rw [hdd t ht]
    exact (norm_sub_le _ _).trans (by
      rw [two_mul]
      exact add_le_add
        ((ContinuousMap.norm_le _ hB).mpr (fun s => hB₁ t ht s _))
        ((ContinuousMap.norm_le _ hB).mpr (fun s => hB₂ t ht s _)))
  have hd₀ (a : ParameterPath Θ) : d 0 a = 0 := by simp [d, h₁.init, h₂.init]
  have hdabs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (a : ParameterPath Θ) :
      ‖d t a‖ ≤ 2 * B * T := by
    have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right ht.2
    have h :=
      norm_image_sub_le_of_norm_deriv_le_segment'
        (fun r hr => (hD r (hsub hr) a).mono hsub)
        (fun r hr => hDabs r (hsub (Ico_subset_Icc_self hr)) a) t ⟨ht.1, le_rfl⟩
    rw [hd₀ a, sub_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  let u (t : ℝ) : ParameterPath Θ →ᵇ ParameterPath Θ :=
    if ht : t ∈ Icc (0 : ℝ) T then
      BoundedContinuousFunction.ofNormedAddCommGroup (d t)
        ((h₁.continuous_label ⟨t, ht⟩).sub (h₂.continuous_label ⟨t, ht⟩))
        (2 * B * T) (hdabs t ht)
    else 0
  have hu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (a : ParameterPath Θ) : u t a = d t a := by
    dsimp only [u]
    rw [dif_pos ht]
    rfl
  have hu0 : u 0 = 0 := by
    ext a
    rw [hu 0 ⟨le_rfl, hT⟩ a, hd₀ a]
    rfl
  have huD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (a : ParameterPath Θ) :
      HasDerivWithinAt (fun r => u r a) (dd t a) (Icc 0 T) t :=
    (hD t ht a).congr_of_mem (fun r hr => hu r hr a) ht
  have huRel (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (a : ParameterPath Θ) :
      ‖dd t a‖ ≤ (2 * K) * ‖u t‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg (by positivity) (norm_nonneg (u t)))).mpr
    intro s
    rw [hdd t ht]
    have hδ (b : ParameterPath Θ) : ‖Ψ₁ t b - Ψ₂ t b‖ ≤ ‖u t‖ := by
      rw [← show u t b = Ψ₁ t b - Ψ₂ t b from hu t ht b]
      exact BoundedContinuousFunction.norm_coe_le_norm (u t) b
    have hδs : ‖Ψ₁ t a s - Ψ₂ t a s‖ ≤ ‖u t‖ :=
      (ContinuousMap.norm_coe_le_norm (Ψ₁ t a - Ψ₂ t a) s).trans (hδ a)
    refine (hRel t ht ‖u t‖ (norm_nonneg (u t)) hδ s _ _).trans ?_
    rw [mul_comm (2 : ℝ) K, mul_assoc, two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add hδs le_rfl) hK
  have hU := boundedContinuous_eq_zero_of_eval_deriv_le hT (by positivity : 0 ≤ 2 * B)
    (by positivity : 0 ≤ 2 * K) u dd hu0 huD hDabs huRel
  have hEq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (a : ParameterPath Θ) : Ψ₁ t a = Ψ₂ t a := by
    apply sub_eq_zero.mp
    rw [← show u t a = Ψ₁ t a - Ψ₂ t a from hu t ht a, hU t ht]
    rfl
  exact ⟨hEq, fun t ht => by rw [h₁.law t ht, h₂.law t ht, funext (hEq t ht)]⟩

end CompositionalNetwork
