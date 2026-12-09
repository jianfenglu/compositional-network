import CompositionalNetwork.CLT.NativeParameterErrorExactDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integrating the exact parameter error derivative at each real native
layer. This supplies the identity used by the existing PiLp RMS receiver. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory
open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem nativeParameterError_integrated
    (L : ℕ+) {T : ℝ}
    (q v : ℝ → PiLp 2 (fun _ : Fin L => E))
    (hQ0 : q 0 = 0) (hq : Continuous q) (hv : Continuous v)
    (hD : ∀ t ∈ Icc 0 T, ∀ j : Fin L,
      HasDerivWithinAt (fun r => q r j) (v t j) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, ∀ j : Fin L, q t j = ∫ r in 0..t, v r j := by
  intro t ht j
  let P : PiLp 2 (fun _ : Fin L => E) →L[ℝ] E := PiLp.proj 2 _ j
  have hqc : Continuous (fun r => q r j) := P.continuous.comp hq
  have hvc : Continuous (fun r => v r j) := P.continuous.comp hv
  have hright (r : ℝ) (hr : r ∈ Ioo 0 t) :
      HasDerivWithinAt (fun u => q u j) (v r j) (Ioi r) r := by
    have hrT : r ∈ Ioo 0 T := ⟨hr.1,hr.2.trans_le ht.2⟩
    exact ((hD r ⟨hrT.1.le,hrT.2.le⟩ j).hasDerivAt
      (Icc_mem_nhds hrT.1 hrT.2)).hasDerivWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hqc.continuousOn
    hright (hvc.intervalIntegrable (μ := volume) 0 t)
  simpa only [hQ0,PiLp.zero_apply,sub_zero] using h.symm

end CompositionalNetwork.CLT
