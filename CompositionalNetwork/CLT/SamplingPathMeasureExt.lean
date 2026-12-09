import CompositionalNetwork.CLT.SamplingPathObservers
import Mathlib.MeasureTheory.Measure.CharacteristicFunction

/-! Finite scalar readouts determine the law of the whole continuous path. -/
namespace CompositionalNetwork
open MeasureTheory
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [CompleteSpace H] [SecondCountableTopology H]

/-- The real linear span of all single evaluation functionals separates
points. Its finite characters are exactly the recorded finite readouts. -/
theorem samplingPath_probability_ext
    [MeasurableSpace C(SamplingSquare,H)] [BorelSpace C(SamplingSquare,H)]
    (P Q : ProbabilityMeasure C(SamplingSquare,H))
    (h : ∀ j : SamplingReadout H, (∫ f, samplingReadoutTest j f ∂(P : Measure _)) =
      ∫ f, samplingReadoutTest j f ∂(Q : Measure _)) : P = Q := by
  classical
  let V := C(SamplingSquare,H)
  let lab := Finsupp.linearCombination ℝ
    (fun p : SamplingSquare × H => samplingEvalTest p.1 p.2)
  let W := lab.range
  let L : V →ₗ[ℝ] W →ₗ[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ (E:=V) ℝ).toLinearMap₁₂.compl₂ W.subtype
  have hL : Continuous (fun p : V × W => L p.1 p.2) :=
    (continuous_subtype_val.comp continuous_snd).clm_apply continuous_fst
  have hsep (v : V) (hv : v ≠ 0) : L v ≠ 0 := by
    obtain ⟨x,hx⟩ : ∃ x, v x ≠ 0 := by
      by_contra! hn
      apply hv
      ext x
      exact hn x
    have hmem : samplingEvalTest x (v x) ∈ W := by
      refine ⟨Finsupp.single (x,v x) 1,?_⟩
      simp [lab,Finsupp.linearCombination_single]
    intro hzero
    have h := DFunLike.congr_fun hzero ⟨samplingEvalTest x (v x),hmem⟩
    change samplingEvalTest x (v x) v = 0 at h
    rw [samplingEvalTest_apply,real_inner_self_eq_norm_sq] at h
    exact hx (norm_eq_zero.mp (eq_zero_of_pow_eq_zero h))
  apply Subtype.ext
  refine @ext_of_integral_char_eq W _ _ _ Real.probChar V _ _ _ _ _ _ _ L
    Real.continuous_probChar Real.probChar_ne_one hsep hL
    (P : Measure V) (Q : Measure V) _ _ ?_
  intro w
  obtain ⟨c,hc⟩ := w.property
  let E := (Fintype.equivFin (↥c.support)).symm
  let j : SamplingReadout H := ⟨Fintype.card (↥c.support),
    fun i => (E i).val.1, fun i => (c (E i).val) • (E i).val.2, 1⟩
  have hsum (v : V) : L v w = ∑ i, ⟪v (j.point i),j.direction i⟫_ℝ := by
    change w.val v = _
    rw [← hc]
    simp only [lab, Finsupp.linearCombination_apply, Finsupp.sum,
      ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      samplingEvalTest_apply]
    let g (p : SamplingSquare × H) := c p * ⟪v p.1,p.2⟫_ℝ
    change ∑ p ∈ c.support, g p = _
    rw [← Finset.sum_attach]
    change (∑ i ∈ c.support.attach, g i.val) = _
    rw [← Finset.univ_eq_attach]
    exact (E.sum_comp (g ∘ Subtype.val)).symm.trans
      (Finset.sum_congr rfl (fun i _ => by dsimp [j,g]; rw [real_inner_smul_right]))
  have hChar (f : V) :
      BoundedContinuousFunction.char Real.continuous_probChar hL w f = samplingReadoutTest j f := by
    rw [BoundedContinuousFunction.char_apply,Real.probChar_apply,hsum,samplingReadoutTest_apply]
    simp only [j,Complex.ofReal_one,one_mul]
  simp_rw [hChar]
  exact h j

end CompositionalNetwork
