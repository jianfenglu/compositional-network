import CompositionalNetwork.CLT.WeightedMeshVanishing
import Mathlib.Analysis.SpecificLimits.Basic

/-! A fixed physical time mesh times O(L) depth nodes at L⁻² fourth
moment scales. -/
namespace CompositionalNetwork.CLT
open Filter
open scoped ENNReal Topology

theorem tendsto_fixedMesh_weightedNodeRate (m : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    Tendsto (fun n : ℕ => (m:ℝ≥0∞)*((n+2:ℕ):ℝ≥0∞)*
      ENNReal.ofReal (C/((n+1:ℕ):ℝ)^2)) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => (((n:ℝ)+1)⁻¹)) atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
    simpa [one_div] using h
  have hU : Tendsto (fun n : ℕ => ENNReal.ofReal (2*(m:ℝ)*C*((n:ℝ)+1)⁻¹)) atTop (𝓝 0) := by
    have ht := hN.const_mul (2*(m:ℝ)*C)
    have hs := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    simpa only [Function.comp_apply,mul_zero,ENNReal.ofReal_zero] using hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU (fun _ => zero_le _)
  intro n
  have hn : 0 < (n:ℝ)+1 := by positivity
  have hP : (0:ℝ) ≤ (m:ℝ)*((n:ℝ)+2) := by positivity
  have hh : (m:ℝ≥0∞)*((n+2:ℕ):ℝ≥0∞) = ENNReal.ofReal ((m:ℝ)*((n:ℝ)+2)) := by
    rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (m:ℝ))]
    norm_cast
  change (m:ℝ≥0∞)*((n+2:ℕ):ℝ≥0∞)*ENNReal.ofReal (C/((n+1:ℕ):ℝ)^2) ≤
    ENNReal.ofReal (2*(m:ℝ)*C*((n:ℝ)+1)⁻¹)
  rw [hh,← ENNReal.ofReal_mul hP]
  apply ENNReal.ofReal_le_ofReal
  simp only [Nat.cast_add,Nat.cast_one]
  rw [inv_eq_one_div]
  field_simp
  nlinarith only [mul_nonneg (show 0 ≤ (m:ℝ)*C by positivity) (Nat.cast_nonneg n)]

end CompositionalNetwork.CLT
