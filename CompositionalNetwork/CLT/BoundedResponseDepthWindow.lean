import CompositionalNetwork.CLT.ActualDepthSuffix

/-! The bounded pointwise response pays the true length of a depth window.
This is strictly different from the generic L²-operator square-root bound. -/
namespace CompositionalNetwork.CLT
open MeasureTheory Filter Set
open scoped ENNReal

variable {Θ E : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]

def nativeDepthWindow (s t : Depth) : Set (Depth × Θ) :=
  (fun p : Depth × Θ => (p.1 : ℝ)) ⁻¹' Ioc (s : ℝ) (t : ℝ)

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [BorelSpace Θ] in
private theorem measurableSet_nativeDepthWindow (s t : Depth) :
    MeasurableSet (nativeDepthWindow (Θ := Θ) s t) :=
  measurableSet_Ioc.preimage (measurable_subtype_coe.comp measurable_fst)

omit [NormedSpace ℝ Θ] in
private theorem norm_initialDepthWindow_of_ae_bound (f : Depth × Θ → E)
    (B : ℝ) (hB : ∀ᵐ x ∂initialDepthLabelLaw μ₀, ‖f x‖ ≤ B)
    (s t : Depth) (hst : s ≤ t) :
    ‖∫ x in nativeDepthWindow (Θ := Θ) s t, f x ∂initialDepthLabelLaw μ₀‖ ≤
      B * ((t : ℝ) - s) := by
  have hdiff : 0 ≤ (t : ℝ) - s := sub_nonneg.2 hst
  have h := norm_integral_le_of_norm_le_const
    (μ := (initialDepthLabelLaw μ₀).restrict (nativeDepthWindow (Θ := Θ) s t))
    (hB.filter_mono (ae_mono Measure.restrict_le_self))
  rw [Measure.real_def, Measure.restrict_apply_univ] at h
  change ‖∫ x in nativeDepthWindow (Θ := Θ) s t, f x ∂initialDepthLabelLaw μ₀‖ ≤
    B * (initialDepthLabelLaw μ₀ (nativeDepthWindow (Θ := Θ) s t)).toReal at h
  rw [show initialDepthLabelLaw μ₀ (nativeDepthWindow (Θ := Θ) s t) =
      ENNReal.ofReal ((t : ℝ) - s) from initialDepthLabelLaw_depth_window μ₀ s t,
    ENNReal.toReal_ofReal hdiff] at h
  exact h

omit [NormedSpace ℝ Θ] in
/-- Both primitive increments of a single bounded resolved pointwise readout
carry the exact length of the common label window. -/
theorem initialDepthPrimitives_lipschitz_of_ae_bound (f : Depth × Θ → E)
    (hfi : Integrable f (initialDepthLabelLaw μ₀)) (B : ℝ)
    (hB : ∀ᵐ x ∂initialDepthLabelLaw μ₀, ‖f x‖ ≤ B)
    (s t : Depth) (hst : s ≤ t) :
    (‖(∫ x in nativeDepthWindow (Θ := Θ) 0 t, f x ∂initialDepthLabelLaw μ₀) -
        (∫ x in nativeDepthWindow (Θ := Θ) 0 s, f x ∂initialDepthLabelLaw μ₀)‖ ≤
      B * ((t : ℝ) - s)) ∧
    (‖(∫ x in nativeDepthWindow (Θ := Θ) t responseDepthOne, f x ∂initialDepthLabelLaw μ₀) -
        (∫ x in nativeDepthWindow (Θ := Θ) s responseDepthOne, f x ∂initialDepthLabelLaw μ₀)‖ ≤
      B * ((t : ℝ) - s)) := by
  have hpre : nativeDepthWindow (Θ := Θ) 0 s ⊆ nativeDepthWindow 0 t :=
    fun _ hx => ⟨hx.1, hx.2.trans hst⟩
  have hsuf : nativeDepthWindow (Θ := Θ) t responseDepthOne ⊆
      nativeDepthWindow s responseDepthOne :=
    fun _ hx => ⟨lt_of_le_of_lt hst hx.1, hx.2⟩
  have hprediff :
      nativeDepthWindow (Θ := Θ) 0 t \ nativeDepthWindow 0 s = nativeDepthWindow s t := by
    ext x
    simp only [nativeDepthWindow, mem_diff, mem_preimage, mem_Ioc]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, hn⟩
      exact ⟨lt_of_not_ge fun hx => hn ⟨h₁, hx⟩, h₂⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨⟨s.property.1.trans_lt h₁, h₂⟩, fun hh => (not_le_of_gt h₁) hh.2⟩
  have hsufdiff : nativeDepthWindow (Θ := Θ) s responseDepthOne \
      nativeDepthWindow t responseDepthOne = nativeDepthWindow s t := by
    ext x
    simp only [nativeDepthWindow, mem_diff, mem_preimage, mem_Ioc]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, hn⟩
      exact ⟨h₁, le_of_not_gt fun hx => hn ⟨hx, h₂⟩⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨⟨h₁, h₂.trans t.property.2⟩, fun hh => (not_lt_of_ge h₂) hh.1⟩
  constructor
  · rw [← integral_diff (measurableSet_nativeDepthWindow 0 s) hfi.integrableOn hpre,
      hprediff]
    exact norm_initialDepthWindow_of_ae_bound μ₀ f B hB s t hst
  · rw [norm_sub_rev, ← integral_diff (measurableSet_nativeDepthWindow t responseDepthOne)
        hfi.integrableOn hsuf, hsufdiff]
    exact norm_initialDepthWindow_of_ae_bound μ₀ f B hB s t hst

/-- The integrated C/D coefficients are depth-Lipschitz on the actual bounded
pointwise representative, even though their full Hilbert operators need not be. -/
theorem bounded_initialDepthKernels_depthDifference
    (K : Depth × Θ → Θ →L[ℝ] E)
    (hK : AEStronglyMeasurable K (initialDepthLabelLaw μ₀)) {B : ℝ}
    (hB₀ : 0 ≤ B) (hB : ∀ᵐ x ∂initialDepthLabelLaw μ₀, ‖K x‖ ≤ B)
    (u : InitialParameterHilbert μ₀) {R : ℝ}
    (hu : ∀ᵐ x ∂initialDepthLabelLaw μ₀, ‖u x‖ ≤ R)
    (s t : Depth) (hst : s ≤ t) :
    (‖initialPrefixKernel μ₀ K hK hB₀ hB u t -
        initialPrefixKernel μ₀ K hK hB₀ hB u s‖ ≤ B*R * ((t : ℝ) - s)) ∧
    (‖initialSuffixKernel μ₀ K hK hB₀ hB u t -
        initialSuffixKernel μ₀ K hK hB₀ hB u s‖ ≤ B*R * ((t : ℝ) - s)) := by
  have hi := (memLp_apply_kernel K hK hB u).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hBR : ∀ᵐ x ∂initialDepthLabelLaw μ₀, ‖K x (u x)‖ ≤ B * R := by
    filter_upwards [hB, hu] with x hBx hux
    exact ((K x).le_opNorm _).trans (mul_le_mul hBx hux (norm_nonneg _) hB₀)
  simpa only [initialPrefixKernel_apply, initialSuffixKernel_apply, nativeDepthWindow] using
    initialDepthPrimitives_lipschitz_of_ae_bound μ₀ (fun x => K x (u x)) hi (B*R) hBR s t hst

end CompositionalNetwork.CLT
