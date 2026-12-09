module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! Putting the deterministic fluctuation remainder into true L² and
Bochner expectations. Only L⁴ of the data fields is needed for L² norms. -/

public section
namespace CompositionalNetwork.CLT

open Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {Ω E F U : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup U]

private theorem eLpNorm_normSq (g : Ω → E) (p : ℝ≥0∞) (μ : Measure Ω) :
    eLpNorm (fun x => ‖g x‖ ^ 2) p μ = eLpNorm g (p * 2) μ ^ 2 := by
  have h := eLpNorm_norm_rpow (p := p) (μ := μ) g (q := (2 : ℝ)) (by norm_num)
  have hpow (x : ℝ≥0∞) : x ^ (2 : ℝ) = x ^ (2 : ℕ) := ENNReal.rpow_natCast x 2
  simpa only [Real.rpow_two, ENNReal.ofReal_ofNat, hpow] using h

theorem memLp_normSq {p : ℝ≥0∞} {μ : Measure Ω} {g : Ω → E}
    (hg : MemLp g (p * 2) μ) : MemLp (fun x => ‖g x‖ ^ 2) p μ := by
  refine ⟨(continuous_pow 2).comp_aestronglyMeasurable hg.aestronglyMeasurable.norm, ?_⟩
  rw [eLpNorm_normSq]
  exact ENNReal.pow_lt_top hg.eLpNorm_lt_top

theorem lpNorm_normSq {p : ℝ≥0∞} {μ : Measure Ω} {g : Ω → E}
    (hg : MemLp g (p * 2) μ) :
    lpNorm (fun x => ‖g x‖ ^ 2) p μ = lpNorm g (p * 2) μ ^ 2 := by
  rw [← toReal_eLpNorm (memLp_normSq hg).aestronglyMeasurable,
    ← toReal_eLpNorm hg.aestronglyMeasurable, eLpNorm_normSq, ENNReal.toReal_pow]

private theorem majorant_norm_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → E} {h : Ω → F}
    (hg : MemLp g (p * 2) μ) (hh : MemLp h (p * 2) μ)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    let u (x : Ω) := A * ‖g x‖ ^ 2 + B * ‖h x‖ ^ 2 + C
    MemLp u p μ ∧ lpNorm u p μ ≤ A * lpNorm g (p * 2) μ ^ 2 + B * lpNorm h (p * 2) μ ^ 2 + C := by
  let G : Ω → ℝ := A • (fun x => ‖g x‖ ^ 2)
  let H : Ω → ℝ := B • (fun x => ‖h x‖ ^ 2)
  let W : Ω → ℝ := fun _ => C
  change MemLp (G + H + W) p μ ∧ lpNorm (G + H + W) p μ ≤ _
  have hg' : MemLp G p μ := (memLp_normSq hg).const_smul A
  have hh' : MemLp H p μ := (memLp_normSq hh).const_smul B
  have hw' : MemLp W p μ := memLp_const C
  have hG : lpNorm G p μ = A * lpNorm g (p * 2) μ ^ 2 := by
    dsimp only [G]
    rw [lpNorm_const_smul, lpNorm_normSq hg]
    simp [Real.norm_eq_abs, abs_of_nonneg hA]
  have hH : lpNorm H p μ = B * lpNorm h (p * 2) μ ^ 2 := by
    dsimp only [H]
    rw [lpNorm_const_smul, lpNorm_normSq hh]
    simp [Real.norm_eq_abs, abs_of_nonneg hB]
  have hW : lpNorm W p μ = C := by
    dsimp only [W]
    rw [lpNorm_const' (zero_lt_one.trans_le hp1).ne' hpt]
    simp [Real.norm_eq_abs, abs_of_nonneg hC]
  refine ⟨(hg'.add hh').add hw', ?_⟩
  calc
    _ ≤ (lpNorm G p μ + lpNorm H p μ) + lpNorm W p μ :=
      (lpNorm_add_le (hg'.add hh') hp1).trans (add_le_add (lpNorm_add_le hg' hp1) le_rfl)
    _ = _ := by rw [hG, hH, hW]

/-- A.e. quadratic control supplies true MemLp membership and the norm
bound, including if the raw remainder is only an a.e. representative. -/
theorem lpNorm_le_quadraticMajorant {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → E} {h : Ω → F} {R : Ω → U}
    (hg : MemLp g (p * 2) μ) (hh : MemLp h (p * 2) μ) (hR : AEStronglyMeasurable R μ)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hdom : ∀ᵐ x ∂μ, ‖R x‖ ≤ A * ‖g x‖ ^ 2 + B * ‖h x‖ ^ 2 + C) :
    MemLp R p μ ∧
      lpNorm R p μ ≤ A * lpNorm g (p * 2) μ ^ 2 + B * lpNorm h (p * 2) μ ^ 2 + C := by
  obtain ⟨hU, hN⟩ := majorant_norm_le hp1 hpt hg hh hA hB hC
  have hel := eLpNorm_mono_ae_real (p := p) hdom
  refine ⟨⟨hR, hel.trans_lt hU.eLpNorm_lt_top⟩, ?_⟩
  calc
    lpNorm R p μ ≤ lpNorm (fun x => A * ‖g x‖ ^ 2 + B * ‖h x‖ ^ 2 + C) p μ := by
      rw [← toReal_eLpNorm hR, ← toReal_eLpNorm hU.aestronglyMeasurable]
      exact ENNReal.toReal_mono hU.eLpNorm_ne_top hel
    _ ≤ _ := hN

/-- The parameter remainder expectation only needs L² of its data
fluctuations, unlike the separate L² norms of the forward/adjoint rows. -/
theorem norm_integral_le_quadraticMajorant
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → E} {h : Ω → F}
    {R : Ω → V}
    (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) (hR : AEStronglyMeasurable R μ)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hdom : ∀ᵐ x ∂μ, ‖R x‖ ≤ A * ‖g x‖ ^ 2 + B * ‖h x‖ ^ 2 + C) :
    Integrable R μ ∧ ‖∫ x, R x ∂μ‖ ≤ A * lpNorm g 2 μ ^ 2 + B * lpNorm h 2 μ ^ 2 + C := by
  obtain ⟨hI, hb⟩ := lpNorm_le_quadraticMajorant (p := 1) le_rfl (by simp)
    (by simpa using hg) (by simpa using hh) hR hA hB hC hdom
  rw [lpNorm_one_eq_integral_norm hR, one_mul] at hb
  exact ⟨memLp_one_iff_integrable.mp hI, (norm_integral_le_integral_norm R).trans hb⟩

end CompositionalNetwork.CLT
