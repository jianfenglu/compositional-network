module

public import CompositionalNetwork.CLT.PhysicalRemainderRows
public import CompositionalNetwork.CLT.RemainderDataMarginal

/-! Literal physical Taylor errors of the three finite equations, assessed
on the original forward marginal and the original joint data law. -/

public section
namespace CompositionalNetwork.CLT

open MeasureTheory Filter
open scoped ENNReal NNReal

variable {X Y Z Θ : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  {φ : Z → Θ → Z}

@[expose] noncomputable def forwardTaylorRemainderRaw
    (φ : Z → Θ → Z) (z g : X → Z) (a q : Θ) (δ : ℝ) (x : X) : Z :=
  δ • (φ (z x + δ • g x) (a + δ • q) - φ (z x) a -
    δ • (continuumStatePartial φ (z x) a (g x) + continuumParameterPartial φ (z x) a q))

@[expose] noncomputable def adjointTaylorRemainderRaw
    (φ : Z → Θ → Z) (z g : X → Z) (a q : Θ) (p p' h : X × Y → Z) (δ : ℝ) (xy : X × Y) : Z :=
  δ • transposeRowRemainder (Function.uncurry (continuumStatePartial φ))
    (z xy.1, a) (g xy.1) q (p xy) (p' xy) (h xy) δ

@[expose] noncomputable def parameterTaylorRemainderRaw
    (φ : Z → Θ → Z) (z g : X → Z) (a q : Θ) (p p' h : X × Y → Z) (δ : ℝ) (xy : X × Y) : Θ :=
  (-δ⁻¹) • transposeRowRemainder (Function.uncurry (continuumParameterPartial φ))
    (z xy.1, a) (g xy.1) q (p xy) (p' xy) (h xy) δ

omit [CompleteSpace Z] [CompleteSpace Θ] in
theorem actualForwardRemainder_L2
    {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ] {K : ℝ≥0}
    (hReg : ContinuumResidualRegularity φ K)
    (z g : X → Z) (a q : Θ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hg : MemLp g 4 (ρ.map Prod.fst))
    (hR : AEStronglyMeasurable (forwardTaylorRemainderRaw φ z g a q δ) (ρ.map Prod.fst)) :
    let c := (((K + K) + (K + K) : ℝ≥0) : ℝ)
    MemLp (forwardTaylorRemainderRaw φ z g a q δ) 2 (ρ.map Prod.fst) ∧
    lpNorm (forwardTaylorRemainderRaw φ z g a q δ) 2 (ρ.map Prod.fst)
      ≤ c * δ ^ 3 * (lpNorm g 4 (ρ.map Prod.fst) ^ 2 + ‖q‖ ^ 2) := by
  intro c
  let μ := ρ.map Prod.fst
  letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hρ : MemLp (fun _ : X => q) 4 μ := memLp_const q
  have hp : (2 : ℝ≥0∞) * 2 = 4 := by norm_num
  have hA : 0 ≤ c * δ ^ 3 := by positivity
  have h := lpNorm_le_quadraticMajorant (p := 2) (μ := μ) (by norm_num) (by simp)
    (g := g) (h := fun _ : X => q) (by rwa [hp]) (by rwa [hp]) hR hA hA (le_refl (0 : ℝ)) (by
      filter_upwards with x
      have hx := norm_actualForwardTaylorRow_le hReg (z x) (g x) a q hδ
      change ‖forwardTaylorRemainderRaw φ z g a q δ x‖ ≤ _ at hx
      exact hx.trans_eq (by dsimp [c]; ring))
  have hq : lpNorm (fun _ : X => q) 4 μ = ‖q‖ := by
    rw [lpNorm_const' (by norm_num) (by simp)]
    simp
  rw [hp, hq] at h
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

set_option maxHeartbeats 1500000 in
omit [CompleteSpace Θ] in
theorem exists_actualAdjointRemainder_L2
    {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ] {K K₃ : ℝ≥0}
    (hReg : ContinuumResidualRegularity φ K)
    (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hB : JointThirdBound φ K₃)
    {M S : ℝ} (hM : 0 ≤ M) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z g : X → Z) (a q : Θ) (p p' h : X × Y → Z) (δ : ℝ),
      0 < δ → MemLp g 4 (ρ.map Prod.fst) → MemLp h 4 ρ →
      AEStronglyMeasurable (adjointTaylorRemainderRaw φ z g a q p p' h δ) ρ →
      (∀ᵐ xy ∂ρ, ‖p xy‖ ≤ M ∧ ‖p' xy - p xy‖ ≤ S * δ ^ 2) →
      MemLp (adjointTaylorRemainderRaw φ z g a q p p' h δ) 2 ρ ∧
      lpNorm (adjointTaylorRemainderRaw φ z g a q p p' h δ) 2 ρ
        ≤ C * δ ^ 3 * (1 + lpNorm g 4 (ρ.map Prod.fst) ^ 2 + ‖q‖ ^ 2 + lpNorm h 4 ρ ^ 2) := by
  obtain ⟨C, hC, hRow⟩ := exists_actualAdjointRemainderRow hReg h₃ hB hM hS
  refine ⟨C, hC, ?_⟩
  intro z g a q p p' h δ hδ hg hh hR hP
  have hA : 0 ≤ C * δ ^ 3 := by positivity
  have h := lpNorm_le_quadraticMajorant_joint hg hh hR hA hA
    (mul_nonneg hA (by positivity : 0 ≤ 1 + ‖q‖ ^ 2)) (by
      filter_upwards [hP] with xy hxy
      exact (hRow (z xy.1, a) (g xy.1) q (p xy) (p' xy) (h xy) δ hδ hxy.1 hxy.2).trans_eq (by ring))
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

set_option maxHeartbeats 1500000 in
theorem exists_actualParameterRemainder_expectation
    {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ] {K K₃ : ℝ≥0}
    (hReg : ContinuumResidualRegularity φ K)
    (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hB : JointThirdBound φ K₃)
    {M S : ℝ} (hM : 0 ≤ M) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z g : X → Z) (a q : Θ) (p p' h : X × Y → Z) (δ : ℝ),
      0 < δ → MemLp g 2 (ρ.map Prod.fst) → MemLp h 2 ρ →
      AEStronglyMeasurable (parameterTaylorRemainderRaw φ z g a q p p' h δ) ρ →
      (∀ᵐ xy ∂ρ, ‖p xy‖ ≤ M ∧ ‖p' xy - p xy‖ ≤ S * δ ^ 2) →
      Integrable (parameterTaylorRemainderRaw φ z g a q p p' h δ) ρ ∧
      ‖∫ xy, parameterTaylorRemainderRaw φ z g a q p p' h δ xy ∂ρ‖
        ≤ C * δ * (1 + lpNorm g 2 (ρ.map Prod.fst) ^ 2 + ‖q‖ ^ 2 + lpNorm h 2 ρ ^ 2) := by
  obtain ⟨C, hC, hRow⟩ := exists_actualParameterRemainderRow hReg h₃ hB hM hS
  refine ⟨C, hC, ?_⟩
  intro z g a q p p' h δ hδ hg hh hR hP
  have hA : 0 ≤ C * δ := by positivity
  have h := norm_integral_le_quadraticMajorant_joint hg hh hR hA hA
    (mul_nonneg hA (by positivity : 0 ≤ 1 + ‖q‖ ^ 2)) (by
      filter_upwards [hP] with xy hxy
      exact (hRow (z xy.1, a) (g xy.1) q (p xy) (p' xy) (h xy) δ hδ hxy.1 hxy.2).trans_eq (by ring))
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

end CompositionalNetwork.CLT
