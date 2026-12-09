import CompositionalNetwork.CLT.HilbertSecondMoment

/-! Independence of a fresh variable from a finite partial Hilbert sum. -/
namespace CompositionalNetwork
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ProbabilityTheory

variable {Ω H ι : Type*} [MeasurableSpace Ω]
variable [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem indepFun_finset_sum_fresh
    {μ : Measure Ω} (X : ι → Ω → H) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (S : Finset ι) {i : ι} (hS : i ∉ S) :
    IndepFun (fun ω => ∑ j ∈ S, X j ω) (X i) μ := by
  classical
  let T : Finset ι := {i}
  have hT : i ∈ T := by simp [T]
  have hST : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro j hjS hjT
    have hj : j = i := by simpa [T] using hjT
    exact hS (hj ▸ hjS)
  let G (f : S → H) := ∑ j : S, f j
  let J (f : T → H) := f ⟨i,hT⟩
  have hG : Measurable G := Finset.measurable_sum Finset.univ fun j _ => measurable_pi_apply j
  have hJ : Measurable J := measurable_pi_apply (X := fun _ : T => H) ⟨i,hT⟩
  have H := (iIndepFun.indepFun_finset S T hST hi hX).comp hG hJ
  have hGE (ω : Ω) : G (fun j : S => X j ω) = ∑ j ∈ S, X j ω := by
    change ∑ j : S, X j ω = _
    exact Finset.sum_attach S (fun j => X j ω)
  simpa only [Function.comp_def, hGE, J] using H

end CompositionalNetwork
