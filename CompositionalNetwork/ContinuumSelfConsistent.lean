module

public import CompositionalNetwork.ContinuumPathFlow
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section

/-!
# Self-consistency as an ODE of bounded displacements

The initial labels need not have bounded support. The evolving label map
is represented as the identity plus a bounded continuous displacement;
its actual pushforward enters the field. Given bounded spatially
Lipschitz velocities with the same-label law stability estimate, this
supremum-norm Banach-space ODE constructs the self-consistent law on the
entire finite horizon. The analytic velocity assumptions must be supplied
for the manuscript's field.
-/

namespace CompositionalNetwork

open MeasureTheory Set Metric
open scoped NNReal BoundedContinuousFunction

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
variable [MeasurableSpace P] [BorelSpace P]

/-- The genuine time law from a bounded displacement of the original
label (the label itself need not be bounded). -/
noncomputable def displacementLaw (μ₀ : Measure P) (u : P →ᵇ P) : Measure P :=
  μ₀.map (fun γ => γ + u γ)

omit [NormedSpace ℝ P] [CompleteSpace P] [MeasurableSpace P] [BorelSpace P] in
theorem continuous_displacedLabel (u : P →ᵇ P) : Continuous (fun γ => γ + u γ) :=
  continuous_id.add u.continuous

instance displacementLaw_probability (μ₀ : Measure P) [IsProbabilityMeasure μ₀] (u : P →ᵇ P) :
    IsProbabilityMeasure (displacementLaw μ₀ u) :=
  Measure.isProbabilityMeasure_map (continuous_displacedLabel u).measurable.aemeasurable

omit [NormedSpace ℝ P] [CompleteSpace P] [BorelSpace P] in
@[simp] theorem displacementLaw_zero (μ₀ : Measure P) :
    displacementLaw μ₀ (0 : P →ᵇ P) = μ₀ := by
  simp [displacementLaw]

omit [BorelSpace P] in
/-- Conditional on the genuine spatial and same-label law Lipschitz
estimates for a prescribed law-dependent velocity, build the actual
self-consistent path evolution. The output includes the field on the
complete displacement Banach space, its coordinate formula, exact
initial law and derivative, with uniqueness among displacement
solutions to this equation. -/
theorem exists_selfConsistentDisplacement
    (μ₀ : Measure P) (w : Measure P → P → P)
    {B K Kμ T : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) (hKμ : 0 ≤ Kμ) (hT : 0 ≤ T)
    (hBound : ∀ u : P →ᵇ P, ∀ a, ‖w (displacementLaw μ₀ u) a‖ ≤ B)
    (hSpace : ∀ u : P →ᵇ P, ∀ a b,
      ‖w (displacementLaw μ₀ u) a - w (displacementLaw μ₀ u) b‖ ≤ K * ‖a - b‖)
    (hLaw : ∀ u v : P →ᵇ P, ∀ a,
      ‖w (displacementLaw μ₀ u) a - w (displacementLaw μ₀ v) a‖ ≤ Kμ * ‖u - v‖) :
    ∃ (A : (P →ᵇ P) → (P →ᵇ P)) (u : ℝ → (P →ᵇ P)),
      (∀ v a, A v a = w (displacementLaw μ₀ v) (a + v a)) ∧
      u 0 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt u (A (u t)) (Icc 0 T) t) ∧
      Continuous (fun x : Icc (0 : ℝ) T × P => x.2 + u x.1 x.2) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ a,
        HasDerivWithinAt (fun r => a + u r a)
          (w (displacementLaw μ₀ (u t)) (a + u t a)) (Icc 0 T) t) ∧
      (∀ v, v 0 = 0 →
        (∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt v (A (v t)) (Icc 0 T) t) →
        EqOn u v (Icc 0 T)) := by
  let K₀ : ℝ≥0 := ⟨K, hK⟩
  have hw (u : P →ᵇ P) : LipschitzWith K₀ (w (displacementLaw μ₀ u)) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa only [dist_eq_norm] using hSpace u a b
  let A (u : P →ᵇ P) : P →ᵇ P := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun a => w (displacementLaw μ₀ u) (a + u a))
    ((hw u).continuous.comp (continuous_displacedLabel u)) B (fun a => hBound u (a + u a))
  have hA (u : P →ᵇ P) (a : P) : A u a = w (displacementLaw μ₀ u) (a + u a) := rfl
  have hABound (u : P →ᵇ P) : ‖A u‖ ≤ B :=
    (BoundedContinuousFunction.norm_le hB).mpr fun a => by rw [hA]; exact hBound u _
  let L : ℝ≥0 := ⟨K + Kμ, add_nonneg hK hKμ⟩
  have hALip : LipschitzWith L A := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    simp only [dist_eq_norm]
    apply (BoundedContinuousFunction.norm_le
      (mul_nonneg (add_nonneg hK hKμ) (norm_nonneg (u - v)))).mpr
    intro a
    change ‖A u a - A v a‖ ≤ (K + Kμ) * ‖u - v‖
    rw [hA, hA]
    calc
      _ ≤ ‖w (displacementLaw μ₀ u) (a + u a) - w (displacementLaw μ₀ u) (a + v a)‖ +
          ‖w (displacementLaw μ₀ u) (a + v a) - w (displacementLaw μ₀ v) (a + v a)‖ := by
        simp only [← dist_eq_norm]
        exact dist_triangle _ _ _
      _ ≤ K * ‖(a + u a) - (a + v a)‖ + Kμ * ‖u - v‖ :=
        add_le_add (hSpace u _ _) (hLaw u v _)
      _ ≤ K * ‖u - v‖ + Kμ * ‖u - v‖ := by
        rw [show (a + u a) - (a + v a) = u a - v a by abel]
        exact add_le_add (mul_le_mul_of_nonneg_left
          (BoundedContinuousFunction.norm_coe_le_norm (u - v) a) hK) le_rfl
      _ = _ := by rw [add_mul]
  let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
  let R : ℝ≥0 := ⟨B * T + 1, by positivity⟩
  let M : ℝ≥0 := ⟨B, hB⟩
  have hPicard : IsPicardLindelof (fun _ => A) t₀ (0 : P →ᵇ P) R 0 M L := by
    apply IsPicardLindelof.of_time_independent (fun a _ => hABound a) hALip.lipschitzOnWith
    change B * max (T - 0) (0 - 0) ≤ B * T + 1 - 0
    simp [hT]
  obtain ⟨u, hu, huD⟩ := hPicard.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨A, u, hA, hu, huD, ?_, ?_, ?_⟩
  · have hc : Continuous (fun t : Icc (0 : ℝ) T => u t) :=
      continuousOn_iff_continuous_restrict.mp (HasDerivWithinAt.continuousOn huD)
    exact continuous_snd.add
      (continuous_eval.comp ((hc.comp continuous_fst).prodMk continuous_snd))
  · intro t ht a
    let ev : (P →ᵇ P) →L[ℝ] P := BoundedContinuousFunction.evalCLM ℝ a
    have he := ev.hasFDerivAt.comp_hasDerivWithinAt t (huD t ht)
    have hd := he.const_add a
    change HasDerivWithinAt (fun r => a + u r a) (A (u t) a) (Icc 0 T) t at hd
    exact (hA (u t) a) ▸ hd
  · intro v hv hvD
    apply ODE_solution_unique_of_mem_Icc_right (v := fun _ => A) (s := fun _ => univ) (K := L)
      (fun _ _ => hALip.lipschitzOnWith) (HasDerivWithinAt.continuousOn huD)
      (fun t ht => (huD t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (fun _ _ => mem_univ _) (HasDerivWithinAt.continuousOn hvD)
      (fun t ht => (hvD t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (fun _ _ => mem_univ _)
    exact hu.trans hv.symm

end CompositionalNetwork
