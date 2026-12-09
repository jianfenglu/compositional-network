module

public import CompositionalNetwork.LLN.ParameterCouplingFeedback
public import CompositionalNetwork.LLN.FiniteTrajectoryProfiles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The actual fixed-time residual in the parameter Grönwall inequality
The finite profiles use the original forward map and ordinary
random-terminal adjoint. The auxiliary errors are the two separate
inputs supplied by Lemmas 3.1 and 3.2, on one common initialization law.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace CompositionalNetwork

/-- The actual grid depth includes the terminal index L. -/
noncomputable def parameterCouplingDepth (L : ℕ+) (i : Fin (L.val + 1)) : Depth :=
  ⟨(i.val : ℝ) / (L.val : ℝ), div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr L.property)).mpr (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt)⟩

@[simp] theorem parameterCouplingDepth_incoming (L : ℕ+) (j : Fin L) :
    parameterCouplingDepth L j.castSucc = layerDepth L j := rfl

@[simp] theorem parameterCouplingDepth_last (L : ℕ+) :
    (parameterCouplingDepth L (Fin.last L) : ℝ) = 1 :=
  div_self (Nat.cast_ne_zero.mpr L.property.ne')

theorem parameterCouplingDepth_adjacent (L : ℕ+) (j : Fin L) :
    |(parameterCouplingDepth L j.succ : ℝ) - (layerDepth L j : ℝ)| = 1 / (L.val : ℝ) := by
  change |((j.val + 1 : ℕ) : ℝ) / (L.val : ℝ) - (j.val : ℝ) / (L.val : ℝ)| = _
  push_cast
  rw [← sub_div, add_sub_cancel_left, abs_of_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))]

variable {Ω X Z Θ : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] [SecondCountableTopology Ω]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]

omit [SecondCountableTopology Ω] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
private theorem integrable_continuous_sq_diff_of_bounds
    (ξ : Measure Ω) [IsProbabilityMeasure ξ] {f g : Ω → Z}
    (hf : Continuous f) (hg : Continuous g) {B₁ B₂ : ℝ}
    (hB₁ : ∀ ω, ‖f ω‖ ≤ B₁) (hB₂ : ∀ ω, ‖g ω‖ ≤ B₂) :
    Integrable (fun ω => ‖f ω - g ω‖ ^ 2) ξ := by
  apply Integrable.of_bound (((hf.sub hg).norm.pow 2).aestronglyMeasurable) ((B₁ + B₂) ^ 2)
  filter_upwards [] with ω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hB₁ ω) (hB₂ ω))) 2

set_option maxHeartbeats 1300000 in
omit [SecondCountableTopology Ω] in
/-- The feedback inequality (164) for the literal finite and auxiliary
recurrences, with both auxiliary LLN inputs kept explicit and supported
by the same initialization law. The finite outgoing adjoint is compared
to the incoming continuum depth only after applying the shift estimate. -/
theorem parameterCoupling_actual_dataResidual_feedback
    (ξ : Measure Ω) [IsProbabilityMeasure ξ] (ρ : Measure (X × Z)) [IsProbabilityMeasure ρ]
    (L : ℕ+) (V : X →L[ℝ] Z) {φ : Z → Θ → Z} {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    (hZZ : ∀ z a, ‖fderiv ℝ (fun x => continuumStatePartial φ x a) z‖ ≤ (K : ℝ))
    (hZΘ : ∀ z a, ‖fderiv ℝ (continuumStatePartial φ z) a‖ ≤ (K : ℝ))
    (θf θa : Ω → Fin L → Θ) (hθf : Continuous θf) (hθa : Continuous θa)
    (z : ℝ → X → Z) (p : ℝ → X → Z → Z) (j : Fin L)
    (hz : ∀ s : Depth, Continuous (fun x : X => z s x))
    (hp : ∀ s : Depth, Continuous (fun xy : X × Z => p s xy.1 xy.2))
    {R S P C_F C_P Kp : ℝ} (hCF : 0 ≤ C_F) (hCP : 0 ≤ C_P)
    (hBound : ∀ᵐ xy : X × Z ∂ρ, ‖V xy.1‖ ≤ R ∧ ‖xy.2‖ ≤ S ∧
      (∀ s : Depth, ‖z s xy.1‖ ≤ Real.exp K * R) ∧
      (∀ s : Depth, ‖p s xy.1 xy.2‖ ≤ P) ∧
      (∀ r s : Depth, ‖p r xy.1 xy.2 - p s xy.1 xy.2‖ ≤ Kp * |(r : ℝ) - (s : ℝ)|))
    (hI : ∀ i, Integrable (fun ω => ‖θf ω i - θa ω i‖ ^ 2) ξ)
    (hAuxF : ∀ᵐ xy : X × Z ∂ρ, (∫ ω,
      ‖forwardState L φ (θa ω) (V xy.1) j.castSucc - z (layerDepth L j) xy.1‖ ^ 2 ∂ξ) ≤ C_F / (L.val : ℝ))
    (hAuxP : ∀ᵐ xy : X × Z ∂ρ,
      let hd := fun a => (hReg.smooth.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.comp
        (differentiable_id.prodMk (differentiable_const (c := a)))
      (∫ ω, ‖networkAdjoint L φ hd (θa ω) (V xy.1) xy.2 j.succ -
        p (parameterCouplingDepth L j.succ) xy.1 xy.2‖ ^ 2 ∂ξ) ≤ C_P / (L.val : ℝ)) :
    let hd := fun a => (hReg.smooth.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.comp
      (differentiable_id.prodMk (differentiable_const (c := a)))
    let Cq := Real.exp K * max 1 (K : ℝ)
    let Cp := Real.exp K * max 1 ((K : ℝ) * (Real.exp K * (Real.exp K * R + S)))
    let C₁ := Cq ^ 2
    let C₃ := 3 * Cp ^ 2 * (2 * Cq ^ 2 + 1)
    let C := 2 * (C₁ + C_F) + 4 * (C₃ + C_P) + 2 * Kp ^ 2
    let A := parameterCouplingError ξ L.val (fun _ i ω => θf ω i - θa ω i) 0
    let Rz ω := ∫ xy, ‖forwardState L φ (θf ω) (V xy.1) j.castSucc - z (layerDepth L j) xy.1‖ ^ 2 ∂ρ
    let Rp ω := ∫ xy, ‖networkAdjoint L φ hd (θf ω) (V xy.1) xy.2 j.succ -
        p (layerDepth L j) xy.1 xy.2‖ ^ 2 ∂ρ
    Integrable Rz ξ ∧ Integrable Rp ξ ∧
      (∫ ω, Rz ω ∂ξ) + (∫ ω, Rp ω ∂ξ) ≤ C * (A + 1 / (L.val : ℝ)) := by
  intro hd Cq Cp C₁ C₃ C A Rz Rp
  let s₀ := layerDepth L j
  let s₁ := parameterCouplingDepth L j.succ
  let D₁ := Real.exp K * R
  let M := D₁ + S
  let D₂ := Real.exp K * M
  let zf (ω : Ω) (xy : X × Z) := forwardState L φ (θf ω) (V xy.1) j.castSucc
  let za (ω : Ω) (xy : X × Z) := forwardState L φ (θa ω) (V xy.1) j.castSucc
  let pf (ω : Ω) (xy : X × Z) := networkAdjoint L φ hd (θf ω) (V xy.1) xy.2 j.succ
  let pa (ω : Ω) (xy : X × Z) := networkAdjoint L φ hd (θa ω) (V xy.1) xy.2 j.succ
  have hzB (xy : X × Z) (hxy : ‖V xy.1‖ ≤ R) (θ : Fin L → Θ) (i : Fin (L.val + 1)) :
      ‖forwardState L φ θ (V xy.1) i‖ ≤ D₁ :=
    (norm_forwardState_le_exp φ K.coe_nonneg hReg.zero hd hReg.state_bound L θ (V xy.1) i).trans
      (mul_le_mul_of_nonneg_left hxy (Real.exp_nonneg _))
  have hpB (xy : X × Z) (hx : ‖V xy.1‖ ≤ R) (hy : ‖xy.2‖ ≤ S)
      (θ : Fin L → Θ) (i : Fin (L.val + 1)) :
      ‖networkAdjoint L φ hd θ (V xy.1) xy.2 i‖ ≤ D₂ :=
    (norm_networkAdjoint_le φ K.coe_nonneg hReg.zero hd hReg.state_bound L θ (V xy.1) xy.2 i).trans
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hx (Real.exp_nonneg _)) hy)
        (Real.exp_nonneg _))
  have hJCz : Continuous (fun od : Ω × (X × Z) => zf od.1 od.2) :=
    continuous_forwardState_composed L hReg (hθf.comp continuous_fst)
      (V.continuous.comp (continuous_fst.comp continuous_snd)) j.castSucc
  have hJCp : Continuous (fun od : Ω × (X × Z) => pf od.1 od.2) :=
    continuous_networkAdjoint_composed L hReg hd (hθf.comp continuous_fst)
      (V.continuous.comp (continuous_fst.comp continuous_snd)) (continuous_snd.comp continuous_snd) j.succ
  have hJz : Integrable (fun od : Ω × (X × Z) => ‖zf od.1 od.2 - z s₀ od.2.1‖ ^ 2) (ξ.prod ρ) := by
    apply parameterCoupling_product_integrable_of_data_bound ξ ρ
      ((hJCz.sub ((hz s₀).comp (continuous_fst.comp continuous_snd))).norm.pow 2).aestronglyMeasurable
      ((D₁ + D₁) ^ 2)
    filter_upwards [hBound] with xy hxy
    intro ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (hzB xy hxy.1 _ _) (hxy.2.2.1 s₀))) 2
  have hJp : Integrable (fun od : Ω × (X × Z) => ‖pf od.1 od.2 - p s₀ od.2.1 od.2.2‖ ^ 2) (ξ.prod ρ) := by
    apply parameterCoupling_product_integrable_of_data_bound ξ ρ
      ((hJCp.sub ((hp s₀).comp continuous_snd)).norm.pow 2).aestronglyMeasurable
      ((D₂ + P) ^ 2)
    filter_upwards [hBound] with xy hxy
    intro ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (hpB xy hxy.1 hxy.2.1 _ _) (hxy.2.2.2.1 s₀))) 2
  have hA : 0 ≤ A := div_nonneg (Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => sq_nonneg _)))
    (Nat.cast_nonneg _)
  refine ⟨hJz.integral_prod_left, hJp.integral_prod_left, ?_⟩
  apply parameterCoupling_dataResidual_feedback ξ ρ L.property hA (sq_nonneg _) hCF (by positivity) hCP
    zf za pf pa (fun xy => z s₀ xy.1) (fun xy => p s₀ xy.1 xy.2) (fun xy => p s₁ xy.1 xy.2) hJz hJp
  filter_upwards [hBound, hAuxF, hAuxP] with xy hxy hF hP
  have hzf : Continuous (fun ω => zf ω xy) :=
    continuous_forwardState_composed L hReg hθf continuous_const j.castSucc
  have hza : Continuous (fun ω => za ω xy) :=
    continuous_forwardState_composed L hReg hθa continuous_const j.castSucc
  have hpf : Continuous (fun ω => pf ω xy) :=
    continuous_networkAdjoint_composed L hReg hd hθf continuous_const continuous_const j.succ
  have hpa : Continuous (fun ω => pa ω xy) :=
    continuous_networkAdjoint_composed L hReg hd hθa continuous_const continuous_const j.succ
  have Izfa := integrable_continuous_sq_diff_of_bounds ξ hzf hza
    (fun ω => hzB xy hxy.1 _ _) (fun ω => hzB xy hxy.1 _ _)
  have Ipfa := integrable_continuous_sq_diff_of_bounds ξ hpf hpa
    (fun ω => hpB xy hxy.1 hxy.2.1 _ _) (fun ω => hpB xy hxy.1 hxy.2.1 _ _)
  refine ⟨Izfa, integrable_continuous_sq_diff_of_bounds ξ hza continuous_const
      (fun ω => hzB xy hxy.1 _ _) (fun _ => hxy.2.2.1 s₀),
    integrable_continuous_sq_diff_of_bounds ξ hzf continuous_const
      (fun ω => hzB xy hxy.1 _ _) (fun _ => hxy.2.2.1 s₀),
    Ipfa, integrable_continuous_sq_diff_of_bounds ξ hpa continuous_const
      (fun ω => hpB xy hxy.1 hxy.2.1 _ _) (fun _ => hxy.2.2.2.1 s₁),
    integrable_continuous_sq_diff_of_bounds ξ hpf continuous_const
      (fun ω => hpB xy hxy.1 hxy.2.1 _ _) (fun _ => hxy.2.2.2.1 s₁),
    integrable_continuous_sq_diff_of_bounds ξ hpf continuous_const
      (fun ω => hpB xy hxy.1 hxy.2.1 _ _) (fun _ => hxy.2.2.2.1 s₀),
    finiteForward_sq_expectation_le_parameterCoupling ξ L hReg (fun _ => θf) (fun _ => θa) 0 hI _ _ Izfa,
    hF, ?_, hP, ?_⟩
  · exact finiteAdjoint_sq_expectation_le_parameterCoupling ξ L hReg hZZ hZΘ
      (fun _ => θf) (fun _ => θa) 0 hI (V xy.1) xy.2 j.succ
      (Eventually.of_forall (fun ω => max_le
        ((norm_sub_le _ _).trans (add_le_add (hzB xy hxy.1 _ (Fin.last L)) hxy.2.1))
        ((norm_sub_le _ _).trans (add_le_add (hzB xy hxy.1 _ (Fin.last L)) hxy.2.1)))) hd Ipfa
  · simpa [s₀, s₁, parameterCouplingDepth_adjacent, div_eq_mul_inv] using hxy.2.2.2.2 s₁ s₀

end CompositionalNetwork
