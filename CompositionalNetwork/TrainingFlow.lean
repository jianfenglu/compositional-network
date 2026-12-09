module

public import CompositionalNetwork.TrainingLipschitz
public import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall

/-! # Finite training flow on arbitrary time horizons

Remark 2.4 of the pinned manuscript. For a finite horizon, choose a parameter
ball larger than the maximal displacement given by the uniform velocity
bound. Picard–Lindelöf on that ball gives existence for the entire interval;
uniqueness uses a ball enclosing both solution curves.
-/

@[expose] public section

open MeasureTheory Set Metric Filter
open scoped Topology NNReal

namespace CompositionalNetwork

private theorem exists_solution_on_Icc_of_bounded
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {f : P → P} (hLip : ∀ p r, ∃ K : ℝ≥0, LipschitzOnWith K f (closedBall p r))
    (M : ℝ≥0) (hM : ∀ x, ‖f x‖ ≤ M) (p : P) {T : ℝ} (hT : 0 ≤ T) :
    ∃ g : ℝ → P, g 0 = p ∧ ∀ t ∈ Icc 0 T,
      HasDerivWithinAt g (f (g t)) (Icc 0 T) t := by
  let R : ℝ≥0 := M * Real.toNNReal T + 1
  obtain ⟨K, hK⟩ := hLip p R
  let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
  have hp : IsPicardLindelof (fun _ => f) t₀ p R 0 M K := by
    apply IsPicardLindelof.of_time_independent (fun x _ => hM x) hK
    change (M : ℝ) * max (T - 0) (0 - 0) ≤ (R : ℝ) - 0
    simp only [sub_zero, sub_self, max_eq_left hT, R, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_one, Real.toNNReal_of_nonneg hT]
    change (M : ℝ) * T ≤ (M : ℝ) * T + 1
    linarith
  exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private theorem solutions_eqOn_Icc_of_closedBall_lipschitz
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {f : P → P} (hLip : ∀ p r, ∃ K : ℝ≥0, LipschitzOnWith K f (closedBall p r))
    {T : ℝ} {g h : ℝ → P}
    (hg : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (f (g t)) (Icc 0 T) t)
    (hh : ∀ t ∈ Icc 0 T, HasDerivWithinAt h (f (h t)) (Icc 0 T) t)
    (h0 : g 0 = h 0) : EqOn g h (Icc 0 T) := by
  have hgc := HasDerivWithinAt.continuousOn hg
  have hhc := HasDerivWithinAt.continuousOn hh
  let G : ℝ → ℝ := fun t => max (dist (g t) (g 0)) (dist (h t) (g 0))
  have hgD : ContinuousOn (fun t => dist (g t) (g 0)) (Icc 0 T) :=
    continuous_dist.comp_continuousOn (hgc.prodMk continuousOn_const)
  have hhD : ContinuousOn (fun t => dist (h t) (g 0)) (Icc 0 T) :=
    continuous_dist.comp_continuousOn (hhc.prodMk continuousOn_const)
  have hG : ContinuousOn G (Icc 0 T) :=
    continuous_max.comp_continuousOn (hgD.prodMk hhD)
  obtain ⟨R, hR⟩ := isCompact_Icc.bddAbove_image hG
  obtain ⟨K, hK⟩ := hLip (g 0) R
  have hbound (t : ℝ) (ht : t ∈ Icc 0 T) : G t ≤ R := hR ⟨t, ht, rfl⟩
  have hnhds (t : ℝ) (ht : t ∈ Ico 0 T) : Icc 0 T ∈ 𝓝[Ici t] t := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Iio T, Iio_mem_nhds ht.2, ?_⟩
    intro x hx
    exact ⟨ht.1.trans hx.2, hx.1.le⟩
  apply ODE_solution_unique_of_mem_Icc_right
    (v := fun _ => f) (s := fun _ => closedBall (g 0) R) (K := K)
    (fun _ _ => hK) hgc
    (fun t ht => (hg t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hnhds t ht))
    (fun t ht => mem_closedBall.mpr ((le_max_left _ _).trans (hbound t (Ico_subset_Icc_self ht))))
    hhc
    (fun t ht => (hh t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hnhds t ht))
    (fun t ht => mem_closedBall.mpr ((le_max_right _ _).trans (hbound t (Ico_subset_Icc_self ht))))
    h0

variable {X Z Θ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] [ProperSpace Θ]

variable (ρ : Measure (X × Z)) [IsProbabilityMeasure ρ] (hc : IsCompact ρ.support)
  (L : ℕ+) (V : X →L[ℝ] Z) (φ : Z → Θ → Z)

/-- Finite training flow (5) exists on every prescribed horizon and is
unique on that interval. Outside the interval no value is prescribed. -/
theorem finite_training_flow_on (hφ : ContDiff ℝ 2 (Function.uncurry φ)) {C : ℝ}
    (hC : 0 ≤ C) (hzero : ∀ a, φ 0 a = 0)
    (hDz : ∀ z a, ‖fderiv ℝ (fun w => φ w a) z‖ ≤ C)
    (hDθ : ∀ z a, ‖fderiv ℝ (φ z) a‖ ≤ C)
    (θ₀ : Fin L → Θ) {T : ℝ} (hT : 0 ≤ T) :
    let f := layerVelocity ρ hc L V φ (hφ.of_le (by decide))
    ∃ θ : ℝ → Fin L → Θ, θ 0 = θ₀ ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt θ (f (θ t)) (Icc 0 T) t) ∧
      ∀ g : ℝ → Fin L → Θ, g 0 = θ₀ →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt g (f (g t)) (Icc 0 T) t) →
        EqOn θ g (Icc 0 T) := by
  dsimp only
  let f := layerVelocity ρ hc L V φ (hφ.of_le (by decide))
  let B := ∫ xy : X × Z, C * (Real.exp C * (Real.exp C * ‖V xy.1‖ + ‖xy.2‖)) ∂ρ
  have hB : 0 ≤ B := integral_nonneg fun _ => by positivity
  have hM (θ : Fin L → Θ) : ‖f θ‖ ≤ (⟨B, hB⟩ : ℝ≥0) := by
    change ‖f θ‖ ≤ B
    apply (pi_norm_le_iff_of_nonneg hB).mpr
    exact fun j => norm_layerVelocity_le ρ hc L V φ (hφ.of_le (by decide)) hC hzero hDz hDθ θ j
  let hLip := exists_lipschitzOnWith_layerVelocity_closedBall ρ hc L V φ hφ
  obtain ⟨θ, hθ₀, hθ⟩ := exists_solution_on_Icc_of_bounded hLip ⟨B, hB⟩ hM θ₀ hT
  exact ⟨θ, hθ₀, hθ, fun g hg₀ hg =>
    solutions_eqOn_Icc_of_closedBall_lipschitz hLip hθ hg (hθ₀.trans hg₀.symm)⟩

/-- Global finite-depth training existence and uniqueness on nonnegative
training times (Remark 2.4). Values on negative times are irrelevant. -/
theorem finite_training_flow (hφ : ContDiff ℝ 2 (Function.uncurry φ)) {C : ℝ}
    (hC : 0 ≤ C) (hzero : ∀ a, φ 0 a = 0)
    (hDz : ∀ z a, ‖fderiv ℝ (fun w => φ w a) z‖ ≤ C)
    (hDθ : ∀ z a, ‖fderiv ℝ (φ z) a‖ ≤ C)
    (θ₀ : Fin L → Θ) :
    let f := layerVelocity ρ hc L V φ (hφ.of_le (by decide))
    ∃ θ : ℝ → Fin L → Θ, θ 0 = θ₀ ∧
      (∀ t ∈ Ici 0, HasDerivWithinAt θ (f (θ t)) (Ici 0) t) ∧
      ∀ g : ℝ → Fin L → Θ, g 0 = θ₀ →
        (∀ t ∈ Ici 0, HasDerivWithinAt g (f (g t)) (Ici 0) t) →
        EqOn θ g (Ici 0) := by
  classical
  dsimp only
  let P := Fin L → Θ
  let f := layerVelocity ρ hc L V φ (hφ.of_le (by decide))
  have hfinite (n : ℕ) :=
    finite_training_flow_on ρ hc L V φ hφ hC hzero hDz hDθ θ₀
      (T := (n : ℝ)) (by positivity)
  choose g hg using hfinite
  have hcompat {n m : ℕ} (hnm : n ≤ m) : EqOn (g n) (g m) (Icc 0 (n : ℝ)) := by
    apply (hg n).2.2 (g m) (hg m).1
    have hsub : Icc (0 : ℝ) (n : ℝ) ⊆ Icc 0 (m : ℝ) :=
      Icc_subset_Icc_right (by exact_mod_cast hnm)
    intro t ht
    exact ((hg m).2.1 t (hsub ht)).mono hsub
  let θ : ℝ → P := fun t => g ⌈t⌉₊ t
  have hagree (n : ℕ) : EqOn θ (g n) (Icc 0 (n : ℝ)) := by
    intro t ht
    change g ⌈t⌉₊ t = g n t
    by_cases h : ⌈t⌉₊ ≤ n
    · exact hcompat h ⟨ht.1, Nat.le_ceil _⟩
    · exact (hcompat (show n ≤ ⌈t⌉₊ by omega) ht).symm
  refine ⟨θ, (hg _).1, ?_, ?_⟩
  · intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have htn : t ∈ Icc (0 : ℝ) (n : ℝ) := ⟨ht, hn.le⟩
    have hmem : Icc (0 : ℝ) (n : ℝ) ∈ 𝓝[Ici (0 : ℝ)] t := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Iio (n : ℝ), Iio_mem_nhds hn, ?_⟩
      exact fun x hx => ⟨hx.2, hx.1.le⟩
    have he : θ =ᶠ[𝓝[Ici (0 : ℝ)] t] g n := by
      filter_upwards [hmem] with u hu
      exact hagree n hu
    have hd := ((hg n).2.1 t htn).mono_of_mem_nhdsWithin hmem
    rw [hagree n htn]
    exact hd.congr_of_eventuallyEq he (hagree n htn)
  · intro b hb₀ hb t ht
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have htn : t ∈ Icc (0 : ℝ) (n : ℝ) := ⟨ht, hn.le⟩
    exact (hagree n htn).trans ((hg n).2.2 b hb₀
      (fun u hu => (hb u hu.1).mono fun _ hw => hw.1) htn)

end CompositionalNetwork
