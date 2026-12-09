import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! One physical finite-dimensional output subspace approximates a compact
family of L² random variables, not just a separate truncation per variable. -/
namespace CompositionalNetwork
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal

variable {Ω H : Type*} [MeasurableSpace Ω]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Use a finite subcover by genuine L² simple functions, then span the
finitely many values of all chosen simple functions. The resulting
orthogonal projection works uniformly across the whole compact family. -/
theorem exists_common_projection_for_compact_Lp
    {ν : Measure Ω} {S : Set (Lp H 2 ν)} (hS : IsCompact S) {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : Submodule ℝ H) (P : H →L[ℝ] H), FiniteDimensional ℝ W ∧
      (∀ x, P x ∈ W) ∧ (∀ x, x - P x ∈ Wᗮ) ∧ (∀ x, ‖P x‖ ≤ ‖x‖) ∧
      ∀ u ∈ S, (∫ ω, ‖u ω - P (u ω)‖ ^ 2 ∂ν) < ε ^ 2 := by
  classical
  let ι := Lp.simpleFunc H 2 ν
  let ball (f : ι) := Metric.ball (f : Lp H 2 ν) ε
  have hCover : S ⊆ ⋃ f, ball f := by
    intro x _
    obtain ⟨f, hf⟩ := (Lp.simpleFunc.denseRange (E := H) (μ := ν) (p := 2) (by norm_num)).exists_dist_lt x hε
    exact Set.mem_iUnion.2 ⟨f, Metric.mem_ball.mpr hf⟩
  obtain ⟨J, hJ⟩ := hS.elim_finite_subcover ball (fun _ => Metric.isOpen_ball) hCover
  let A : Set H := ⋃ f ∈ (J : Set ι), Set.range (Lp.simpleFunc.toSimpleFunc f)
  have hFin : A.Finite := J.finite_toSet.biUnion fun f _ => (Lp.simpleFunc.toSimpleFunc f).finite_range
  let W : Submodule ℝ H := Submodule.span ℝ A
  letI hW : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ hFin
  let P : H →L[ℝ] H := W.starProjection
  refine ⟨W, P, hW, fun x => (W.orthogonalProjection x).property,
    W.sub_starProjection_mem_orthogonal, W.norm_starProjection_apply_le, ?_⟩
  intro u hu
  obtain ⟨f, hfU⟩ := Set.mem_iUnion.1 (hJ hu)
  obtain ⟨hfJ, hdist⟩ := Set.mem_iUnion.1 hfU
  let g : Lp H 2 ν := f
  have hBg : ‖u - g‖ < ε := by
    simpa only [ball, Metric.mem_ball, dist_eq_norm] using hdist
  have hMem (x : Ω) : Lp.simpleFunc.toSimpleFunc f x ∈ W := by
    apply Submodule.subset_span
    exact Set.mem_iUnion.2 ⟨f, Set.mem_iUnion.2 ⟨hfJ, ⟨x, rfl⟩⟩⟩
  have hPoint : ∀ᵐ x ∂ν, ‖u x - P (u x)‖ ^ 2 ≤ ‖(u - g) x‖ ^ 2 := by
    filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun f, Lp.coeFn_sub u g] with x hx hg
    have hMin : ‖u x - P (u x)‖ ≤ ‖u x - Lp.simpleFunc.toSimpleFunc f x‖ := by
      change ‖u x - W.starProjection (u x)‖ ≤ _
      rw [Submodule.starProjection_minimal]
      have hBelow : BddBelow (Set.range (fun v : W => ‖u x - (v : H)‖)) :=
        ⟨(0 : ℝ), by rintro y ⟨v, rfl⟩; exact norm_nonneg _⟩
      exact ciInf_le hBelow ⟨_, hMem x⟩
    rw [hg]
    exact pow_le_pow_left₀ (norm_nonneg _) (hMin.trans_eq (congrArg (fun z => ‖u x - z‖) hx)) 2
  have hInt : Integrable (fun x => ‖(u - g) x‖ ^ 2) ν :=
    (Lp.memLp (u - g)).norm.integrable_sq
  have hId : (∫ x, ‖(u - g) x‖ ^ 2 ∂ν) = ‖u - g‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  calc
    _ ≤ ∫ x, ‖(u - g) x‖ ^ 2 ∂ν :=
      integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) hInt hPoint
    _ = ‖u - g‖ ^ 2 := hId
    _ < _ := pow_lt_pow_left₀ hBg (norm_nonneg _) (by norm_num)

end CompositionalNetwork
