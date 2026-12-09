module

public import CompositionalNetwork.CLT.RemainderDataNorms

/-! The exact data marginal transfer: the forward field on X is pulled
back to the same (x,y) used by the adjoint (no independence assumed). -/

public section
namespace CompositionalNetwork.CLT

open MeasureTheory
open scoped ENNReal

variable {X Y E F U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup U]
  {ρ : Measure (X × Y)}

theorem lpNorm_compMeasurePreserving_exact
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {μ : Measure Ω} {ν : Measure Ξ}
    {f : Ω → Ξ} (h : MeasurePreserving f μ ν) {g : Ξ → E} {p : ℝ≥0∞} (hg : MemLp g p ν) :
    lpNorm (g ∘ f) p μ = lpNorm g p ν := by
  rw [← toReal_eLpNorm (hg.comp_measurePreserving h).aestronglyMeasurable,
    ← toReal_eLpNorm hg.aestronglyMeasurable, eLpNorm_comp_measurePreserving hg.aestronglyMeasurable h]

theorem lpNorm_le_quadraticMajorant_joint
    [IsProbabilityMeasure ρ] {g : X → E} {h : X × Y → F} {R : X × Y → U}
    (hg : MemLp g 4 (ρ.map Prod.fst)) (hh : MemLp h 4 ρ) (hR : AEStronglyMeasurable R ρ)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hdom : ∀ᵐ xy ∂ρ, ‖R xy‖ ≤ A * ‖g xy.1‖ ^ 2 + B * ‖h xy‖ ^ 2 + C) :
    MemLp R 2 ρ ∧
      lpNorm R 2 ρ ≤ A * lpNorm g 4 (ρ.map Prod.fst) ^ 2 + B * lpNorm h 4 ρ ^ 2 + C := by
  have hfst : MeasurePreserving (Prod.fst : X × Y → X) ρ (ρ.map Prod.fst) :=
    ⟨measurable_fst, rfl⟩
  have hn := lpNorm_compMeasurePreserving_exact hfst hg
  have hs : (2 : ℝ≥0∞) * 2 = 4 := by norm_num
  have hLip := lpNorm_le_quadraticMajorant (p := 2) (by norm_num) (by simp)
    (g := g ∘ Prod.fst) (by rw [hs]; exact hg.comp_measurePreserving hfst) (by rwa [hs])
    hR hA hB hC hdom
  rw [hs, hn] at hLip
  exact hLip

omit [NormedAddCommGroup U] in
theorem norm_integral_le_quadraticMajorant_joint
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [IsProbabilityMeasure ρ] {g : X → E} {h : X × Y → F} {R : X × Y → V}
    (hg : MemLp g 2 (ρ.map Prod.fst)) (hh : MemLp h 2 ρ) (hR : AEStronglyMeasurable R ρ)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hdom : ∀ᵐ xy ∂ρ, ‖R xy‖ ≤ A * ‖g xy.1‖ ^ 2 + B * ‖h xy‖ ^ 2 + C) :
    Integrable R ρ ∧
      ‖∫ xy, R xy ∂ρ‖ ≤ A * lpNorm g 2 (ρ.map Prod.fst) ^ 2 + B * lpNorm h 2 ρ ^ 2 + C := by
  have hfst : MeasurePreserving (Prod.fst : X × Y → X) ρ (ρ.map Prod.fst) :=
    ⟨measurable_fst, rfl⟩
  simpa only [lpNorm_compMeasurePreserving_exact hfst hg] using
    norm_integral_le_quadraticMajorant (g := g ∘ Prod.fst) (hg.comp_measurePreserving hfst)
      hh hR hA hB hC hdom

end CompositionalNetwork.CLT
