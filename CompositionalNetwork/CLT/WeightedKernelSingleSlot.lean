import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Fubini over one genuine independent initial label, leaving all other
layers fixed, including arbitrary repeated or diagonal labels. -/
namespace CompositionalNetwork
open scoped InnerProductSpace
open MeasureTheory

/-- The exact single-coordinate marginal disintegration of a finite
product law. No assertion of independence of the kernel terms is made. -/
theorem weightedKernel_integral_eq_zero_of_single_slot
    {A : Type*} [MeasurableSpace A] {n : ℕ}
    (μ : Fin (n+1) → Measure A) [∀ i, IsProbabilityMeasure (μ i)]
    (i : Fin (n+1)) (f : (Fin (n+1) → A) → ℝ)
    (hf : Integrable f (Measure.pi μ))
    (h₀ : ∀ a : Fin n → A, (∫ u, f (i.insertNth u a) ∂μ i) = 0) :
    (∫ a, f a ∂Measure.pi μ) = 0 := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => A) i).symm
  let ν := Measure.pi (fun j : Fin n => μ (i.succAbove j))
  have hm : MeasurePreserving e ((μ i).prod ν) (Measure.pi μ) :=
    (measurePreserving_piFinSuccAbove μ i).symm
  have hfE : Integrable (f ∘ e) ((μ i).prod ν) :=
    (hm.integrable_comp_emb e.measurableEmbedding).mpr hf
  rw [← hm.integral_comp']
  change (∫ z, (f ∘ e) z ∂(μ i).prod ν) = 0
  rw [integral_prod_symm _ hfE]
  have hh (a : Fin n → A) :
      (∫ u, (f ∘ e) (u,a) ∂μ i) = 0 := by
    simpa only [Function.comp_apply,e,MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv,Equiv.coe_fn_mk] using h₀ a
  simp_rw [hh]
  exact integral_zero _ _

variable {A H : Type*} [MeasurableSpace A]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- One occurrence in an inner-product product is linear in its only
moving kernel value, so true Bochner centering kills the term. -/
theorem weightedKernel_integral_inner_mul_eq_zero
    (μ : Measure A) (g : A → H) (v : H) (c : ℝ)
    (hg : Integrable g μ) (h₀ : (∫ a, g a ∂μ) = 0) :
    (∫ a, ⟪g a,v⟫_ℝ*c ∂μ) = 0 := by
  let C : H →L[ℝ] ℝ := c • innerSL ℝ v
  have he : (fun a => ⟪g a,v⟫_ℝ*c) = fun a => C (g a) := by
    funext a
    simp only [C,ContinuousLinearMap.smul_apply,innerSL_apply_apply,smul_eq_mul]
    rw [real_inner_comm,mul_comm]
  rw [he,ContinuousLinearMap.integral_comp_comm C hg,h₀,map_zero]

end CompositionalNetwork
