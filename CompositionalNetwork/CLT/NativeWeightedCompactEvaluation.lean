import CompositionalNetwork.CLT.NativeWeightedResponseCompact

/-! Every selected canonical parameter label uses the same physical-time
modulus on a truly compact response family. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory

variable {X Z Θ : Type*} [MeasurableSpace X]
  [NormedAddCommGroup Z] [MeasurableSpace Z]
  [NormedAddCommGroup Θ]
variable {T : ℝ} {ρ : Measure (X × Z)}

set_option maxSynthPendingDepth 3 in
theorem nativeWeightedCompact_evaluation_modulus
    (K : Set (PhysicalResponseModel.PhysicalForcing T ρ ×
      ResponsePath T (BoundedContinuousFunction (Depth×Θ) Θ))) (hK : IsCompact K) :
    (∃ B : ℝ, 0 ≤ B ∧ ∀ w ∈ K, ∀ (t : Icc (0:ℝ) T) (s : Depth),
      ‖(w.1 t).1 s‖ ≤ B ∧ ‖(w.1 t).2 s‖ ≤ B ∧ ∀ a, ‖w.2 t (s,a)‖ ≤ B) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ w ∈ K, ∀ t u, dist t u < δ → ∀ (s : Depth),
      ‖(w.1 t).1 s-(w.1 u).1 s‖ ≤ ε ∧ ‖(w.1 t).2 s-(w.1 u).2 s‖ ≤ ε ∧
        ∀ a, ‖w.2 t (s,a)-w.2 u (s,a)‖ ≤ ε) := by
  constructor
  · obtain ⟨B,hB⟩ := hK.bddAbove_image continuous_norm.continuousOn
    refine ⟨max B 0,le_max_right _ _,?_⟩
    intro w hw t s
    have hBound : ‖w‖ ≤ max B 0 := (hB ⟨w,hw,rfl⟩).trans (le_max_left _ _)
    have h1 : ‖w.1 t‖ ≤ max B 0 :=
      (ContinuousMap.norm_coe_le_norm _ _).trans ((norm_fst_le _).trans hBound)
    have h2 : ‖w.2 t‖ ≤ max B 0 :=
      (ContinuousMap.norm_coe_le_norm _ _).trans ((norm_snd_le _).trans hBound)
    exact ⟨(ContinuousMap.norm_coe_le_norm _ _).trans ((norm_fst_le _).trans h1),
      (ContinuousMap.norm_coe_le_norm _ _).trans ((norm_snd_le _).trans h1),
      fun a => (BoundedContinuousFunction.norm_coe_le_norm _ _).trans h2⟩
  · intro ε hε
    obtain ⟨δ₁,hδ₁,hS⟩ := compactResponse_uniform_time_modulus (hK.image continuous_fst) hε
    obtain ⟨δ₂,hδ₂,hQ⟩ := compactResponse_uniform_time_modulus (hK.image continuous_snd) hε
    refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
    intro w hw t u htu s
    have h1 : ‖w.1 t-w.1 u‖ ≤ ε :=
      (hS w.1 ⟨w,hw,rfl⟩ t u (htu.trans_le (min_le_left _ _))).le
    have h2 : ‖w.2 t-w.2 u‖ ≤ ε :=
      (hQ w.2 ⟨w,hw,rfl⟩ t u (htu.trans_le (min_le_right _ _))).le
    exact ⟨(ContinuousMap.norm_coe_le_norm ((w.1 t).1-(w.1 u).1) s).trans
        ((norm_fst_le (w.1 t-w.1 u)).trans h1),
      (ContinuousMap.norm_coe_le_norm ((w.1 t).2-(w.1 u).2) s).trans
        ((norm_snd_le (w.1 t-w.1 u)).trans h1),
      fun a => (BoundedContinuousFunction.norm_coe_le_norm (w.2 t-w.2 u) (s,a)).trans h2⟩

end CompositionalNetwork.CLT
