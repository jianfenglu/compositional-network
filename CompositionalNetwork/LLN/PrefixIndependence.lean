module

public import CompositionalNetwork.Finite
public import Mathlib.Probability.Independence.Basic

@[expose] public section

/-!
# Independent labels and the strict forward prefix

This module connects the manuscript's actual forward recursion (24) to
the centering mechanism in (129), Appendix B.1, pp. 31–32. The fresh
noise may be any measurable function of the current layer's label.
-/

namespace CompositionalNetwork

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

section Prefix

variable {Z Θ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The state at depth j uses only parameter indices strictly below j. -/
theorem forwardState_eq_of_eq_before
    (L : ℕ+) (φ : Z → Θ → Z) {θ θ' : Fin L → Θ} (z₀ : Z)
    (j : Fin (L.val + 1))
    (heq : ∀ i : Fin L, i.val < j.val → θ i = θ' i) :
    forwardState L φ θ z₀ j = forwardState L φ θ' z₀ j := by
  induction j using Fin.induction with
  | zero => simp only [forwardState_zero]
  | succ j ih =>
    rw [forwardState_succ, forwardState_succ, ih]
    · have hj := heq j (Nat.lt_succ_self j.val)
      rw [hj]
    · intro i hi
      exact heq i (Nat.lt_succ_of_lt hi)

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
variable [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]

/-- The finite forward state is measurable in jointly measurable
layer labels under the initialization sigma-field. -/
theorem measurable_forwardState_of_layers
    (L : ℕ+) {φ : Z → Θ → Z} (hφ : Measurable (Function.uncurry φ))
    {θ : Ω → Fin L → Θ} (hθ : ∀ i, Measurable fun ω => θ ω i)
    (z₀ : Z) (j : Fin (L.val + 1)) :
    Measurable (fun ω => forwardState L φ (θ ω) z₀ j) := by
  induction j using Fin.induction with
  | zero => simpa only [forwardState_zero] using (measurable_const : Measurable (fun _ : Ω => z₀))
  | succ j ih =>
    simp only [forwardState_succ]
    exact ih.add ((hφ.comp (ih.prodMk (hθ j))).const_smul _)

/-- A measurable function of the strict prefix (in particular the
unscaled auxiliary error at the incoming state) is independent of
a function of the fresh parameter at the same layer. This uses
mutual initialization independence, not independence of the trained
network parameters. -/
theorem indepFun_forwardState_sub_fresh
    {E' : Type*} [MeasurableSpace E'] {μ : Measure Ω}
    (L : ℕ+) {φ : Z → Θ → Z} (hφ : Measurable (Function.uncurry φ))
    {θ : Fin L → Ω → Θ} (hθ : ∀ i, Measurable (θ i))
    (hInd : iIndepFun θ μ) (z₀ zRef : Z) (a₀ : Θ) (j : Fin L)
    {noise : Θ → E'} (hnoise : Measurable noise) :
    (fun ω => forwardState L φ (fun i => θ i ω) z₀ j.castSucc - zRef) ⟂ᵢ[μ]
      (fun ω => noise (θ j ω)) := by
  classical
  let S : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => i.val < j.val)
  let T : Finset (Fin L) := {j}
  have hjT : j ∈ T := by simp [T]
  have hST : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro i hiS hiT
    have hij : i = j := by simpa [T] using hiT
    subst i
    simp [S] at hiS
  let extend (f : S → Θ) (i : Fin L) : Θ := if hi : i ∈ S then f ⟨i, hi⟩ else a₀
  have hext (i : Fin L) : Measurable (fun f : S → Θ => extend f i) := by
    by_cases h : i ∈ S
    · simpa [extend, h] using (measurable_pi_apply (X := fun _ : S => Θ) ⟨i, h⟩)
    · simp [extend, h]
  let G (f : S → Θ) : Z := forwardState L φ (extend f) z₀ j.castSucc - zRef
  have hG : Measurable G :=
    (measurable_forwardState_of_layers L hφ hext z₀ j.castSucc).sub measurable_const
  let H (f : T → Θ) : E' := noise (f ⟨j, hjT⟩)
  have hH : Measurable H := hnoise.comp (measurable_pi_apply (X := fun _ : T => Θ) ⟨j, hjT⟩)
  have hbase := (iIndepFun.indepFun_finset S T hST hInd hθ).comp hG hH
  have hG_eq (ω : Ω) :
      G (fun i : S => θ i ω) =
        forwardState L φ (fun i => θ i ω) z₀ j.castSucc - zRef := by
    apply congrArg (fun z : Z => z - zRef)
    apply forwardState_eq_of_eq_before L φ z₀
    intro i hi
    have hiS : i ∈ S := by simpa [S] using hi
    simp [extend, hiS]
  simpa [Function.comp_def, hG_eq, H] using hbase

end Prefix

end CompositionalNetwork
