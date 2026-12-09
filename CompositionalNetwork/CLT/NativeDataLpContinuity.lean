import CompositionalNetwork.CLT.NativeGridIntegrability
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! Fixed-width continuity of data Hilbert classes from uniform-on-support
time control. Continuity of the data representative alone would not suffice. -/
namespace CompositionalNetwork.CLT
open MeasureTheory Set Filter
open scoped ENNReal NNReal

variable {A E X : Type*} [PseudoMetricSpace A] [MeasurableSpace X]
  [NormedAddCommGroup E]
variable (ν : Measure X) [IsProbabilityMeasure ν]

/-- Pathwise A→L² lifting with exact common data measure and no dependence
of the Lipschitz constant on arbitrary representative choices. -/
theorem nativeDataLp_lipschitz_from_ae
    (f : A → X → E) (hf : ∀ t, MemLp (f t) 2 ν)
    (C : ℝ≥0)
    (h : ∀ t r, ∀ᵐ x ∂ν, ‖f t x-f r x‖ ≤ (C : ℝ)*dist t r) :
    LipschitzWith C (fun t => (hf t).toLp (f t)) := by
  apply LipschitzWith.of_dist_le_mul
  intro t r
  rw [dist_eq_norm ((hf t).toLp (f t)) ((hf r).toLp (f r)), ← (hf t).toLp_sub (hf r)]
  have h₀ : 0 ≤ (C : ℝ)*dist t r := mul_nonneg C.coe_nonneg dist_nonneg
  have h₁ : ∀ᵐ x ∂ν, ‖((hf t).sub (hf r)).toLp (f t-f r) x‖ ≤ (C : ℝ)*dist t r := by
    filter_upwards [((hf t).sub (hf r)).coeFn_toLp, h t r] with x hx hh
    simpa only [hx, Pi.sub_apply] using hh
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound h₀ h₁

end CompositionalNetwork.CLT
