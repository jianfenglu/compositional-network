module

public import CompositionalNetwork.LLN.PrefixIndependence
public import CompositionalNetwork.LLN.QuantitativeStep

@[expose] public section

/-!
# Auxiliary forward mean-square LLN at a fixed input and training time

This specializes Appendix B.1 to the already formalized finite forward
recursion (24), with the continuum values and local bounds supplied as
arguments. The exact §2 continuum characteristic construction and its
uniform estimates are separate.
-/

namespace CompositionalNetwork

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ProbabilityTheory

variable {Ω Θ d : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] [Fintype d]
variable [MeasurableSpace (EuclideanSpace ℝ d)] [BorelSpace (EuclideanSpace ℝ d)]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

local notation "Z" => EuclideanSpace ℝ d

/-- Fixed-input auxiliary forward LLN. The hypotheses expose the local
Euler consistency and sampling moments of (124)–(127), not the target
bound (25). Every endpoint is covered and the variance constant is
independent of depth once those local estimates are. -/
theorem auxiliaryForward_secondMoment_le_of_localBounds
    (L : ℕ+) {φ : Z → Θ → Z} (hφ : Measurable (Function.uncurry φ))
    {θ : Fin L → Ω → Θ} (hθ : ∀ i, Measurable (θ i)) (hInd : iIndepFun θ μ)
    (a₀ : Θ) (z₀ : Z) (ref : Fin (L.val + 1) → Z) (hinit : ref 0 = z₀)
    {C B V : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hLip : ∀ a x y, ‖φ x a - φ y a‖ ≤ C * ‖x - y‖)
    (hE : ∀ j, Integrable (fun ω => forwardState L φ (fun i => θ i ω) z₀ j - ref j) μ)
    (hEsq : ∀ j, Integrable
      (fun ω => ‖forwardState L φ (fun i => θ i ω) z₀ j - ref j‖ ^ 2) μ)
    (hX : ∀ i : Fin L, Integrable (fun ω => φ (ref i.castSucc) (θ i ω)) μ)
    (hJsq : ∀ i : Fin L, Integrable (fun ω =>
      ‖(L.val : ℝ)⁻¹ • (φ (ref i.castSucc) (θ i ω) -
        ∫ w, φ (ref i.castSucc) (θ i w) ∂μ)‖ ^ 2) μ)
    (hNoise : ∀ i : Fin L, (∫ ω,
      ‖(L.val : ℝ)⁻¹ • (φ (ref i.castSucc) (θ i ω) -
        ∫ w, φ (ref i.castSucc) (θ i w) ∂μ)‖ ^ 2 ∂μ) ≤ V * ((L.val : ℝ)⁻¹) ^ 2)
    (hDefect : ∀ i : Fin L, ‖(L.val : ℝ)⁻¹ •
      (∫ w, φ (ref i.castSucc) (θ i w) ∂μ) - (ref i.succ - ref i.castSucc)‖ ≤
        B * ((L.val : ℝ)⁻¹) ^ 2)
    (j : Fin (L.val + 1)) :
    (∫ ω, ‖forwardState L φ (fun i => θ i ω) z₀ j - ref j‖ ^ 2 ∂μ) ≤
      (3 * V + 4 * B ^ 2) * Real.exp (2 * C + 3 * C ^ 2 + 1) / (L.val : ℝ) := by
  classical
  let h : ℝ := (L.val : ℝ)⁻¹
  have hh : 0 ≤ h := inv_nonneg.mpr (Nat.cast_nonneg _)
  let state (j : Fin (L.val + 1)) (ω : Ω) := forwardState L φ (fun i => θ i ω) z₀ j
  let error (j : Fin (L.val + 1)) (ω : Ω) := state j ω - ref j
  let mean (i : Fin L) := ∫ ω, φ (ref i.castSucc) (θ i ω) ∂μ
  let inc (i : Fin L) (ω : Ω) := h • (φ (state i.castSucc ω) (θ i ω) -
    φ (ref i.castSucc) (θ i ω))
  let noise (i : Fin L) (ω : Ω) := h • (φ (ref i.castSucc) (θ i ω) - mean i)
  let defect (i : Fin L) : Z := h • mean i - (ref i.succ - ref i.castSucc)
  let e (n : ℕ) (ω : Ω) : Z :=
    if hn : n ≤ L.val then error ⟨n, Nat.lt_succ_of_le hn⟩ ω else 0
  let I (n : ℕ) (ω : Ω) : Z := if hn : n < L.val then inc ⟨n, hn⟩ ω else 0
  let J (n : ℕ) (ω : Ω) : Z := if hn : n < L.val then noise ⟨n, hn⟩ ω else 0
  let K (n : ℕ) (_ : Ω) : Z := if hn : n < L.val then defect ⟨n, hn⟩ else 0
  have e_eq (q : Fin (L.val + 1)) (ω : Ω) : e q.val ω = error q ω := by
    simp [e, Nat.le_of_lt_succ q.isLt]
  have eqI (i : Fin L) (ω : Ω) : I i.val ω = inc i ω := by simp [I, i.isLt]
  have eqJ (i : Fin L) (ω : Ω) : J i.val ω = noise i ω := by simp [J, i.isLt]
  have eqK (i : Fin L) (ω : Ω) : K i.val ω = defect i := by simp [K, i.isLt]
  have makeCross (i : Fin L) : Integrable (fun ω => ⟪error i.castSucc ω, noise i ω⟫_ℝ) μ ∧
      (∫ ω, ⟪error i.castSucc ω, noise i ω⟫_ℝ ∂μ) = 0 := by
    have hVar : Measurable (fun a : Θ => φ (ref i.castSucc) a) :=
      hφ.comp (measurable_const.prodMk measurable_id)
    have hFresh : Measurable (fun a : Θ => h • (φ (ref i.castSucc) a - mean i)) :=
      (hVar.sub measurable_const).const_smul h
    have hIndi := indepFun_forwardState_sub_fresh L hφ hθ hInd z₀ (ref i.castSucc) a₀ i hFresh
    have hJ := integral_scaled_sub_integral_eq_zero (hX i) h
    exact integral_inner_eq_zero_of_indepFun_of_integral_zero hIndi (hE i.castSucc) hJ.1 hJ.2
  have hbase : ∀ᵐ ω ∂μ, e 0 ω = 0 := by
    filter_upwards [] with ω
    rw [show (0 : ℕ) = (0 : Fin (L.val + 1)).val by rfl, e_eq]
    simp [error, state, hinit]
  have hStep (n : ℕ) (hn : n < L.val) :
      ∀ᵐ ω ∂μ, e (n + 1) ω = e n ω + I n ω + J n ω + K n ω := by
    let i : Fin L := ⟨n, hn⟩
    filter_upwards [] with ω
    have g : state i.succ ω = state i.castSucc ω + h • φ (state i.castSucc ω) (θ i ω) :=
      forwardState_succ L φ (fun i => θ i ω) z₀ i
    change e i.succ.val ω = e i.castSucc.val ω + I i.val ω + J i.val ω + K i.val ω
    rw [e_eq i.succ ω, e_eq i.castSucc ω, eqI i ω, eqJ i ω, eqK i ω]
    dsimp only [error, inc, noise, defect]
    rw [g, smul_sub, smul_sub]
    abel
  have hi (n : ℕ) (hn : n < L.val) :
      ∀ᵐ ω ∂μ, ‖I n ω‖ ≤ C * h * ‖e n ω‖ := by
    let i : Fin L := ⟨n, hn⟩
    filter_upwards [] with ω
    change ‖I i.val ω‖ ≤ C * h * ‖e i.castSucc.val ω‖
    rw [eqI, e_eq]
    dsimp only [inc, error]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
    calc
      _ ≤ h * (C * ‖state i.castSucc ω - ref i.castSucc‖) :=
        mul_le_mul_of_nonneg_left (hLip (θ i ω) _ _) hh
      _ = _ := by ring
  have hk (n : ℕ) (hn : n < L.val) : ∀ᵐ ω ∂μ, ‖K n ω‖ ≤ B * h ^ 2 := by
    let i : Fin L := ⟨n, hn⟩
    filter_upwards [] with ω
    change ‖K i.val ω‖ ≤ _
    rw [eqK i ω]
    exact hDefect i
  have he (n : ℕ) (hn : n ≤ L.val) : Integrable (fun ω => ‖e n ω‖ ^ 2) μ := by
    let i : Fin (L.val + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
    simpa only [show n = i.val by rfl, e_eq] using hEsq i
  have hj (n : ℕ) (hn : n < L.val) : Integrable (fun ω => ‖J n ω‖ ^ 2) μ := by
    let i : Fin L := ⟨n, hn⟩
    simpa only [show n = i.val by rfl, eqJ] using hJsq i
  have hcross (n : ℕ) (hn : n < L.val) :
      Integrable (fun ω => ⟪e n ω, J n ω⟫_ℝ) μ ∧
      (∫ ω, ⟪e n ω, J n ω⟫_ℝ ∂μ) = 0 := by
    let i : Fin L := ⟨n, hn⟩
    change Integrable (fun ω => ⟪e i.castSucc.val ω, J i.val ω⟫_ℝ) μ ∧
      (∫ ω, ⟪e i.castSucc.val ω, J i.val ω⟫_ℝ ∂μ) = 0
    simpa only [e_eq, eqJ] using makeCross i
  have hVstep (n : ℕ) (hn : n < L.val) : (∫ ω, ‖J n ω‖ ^ 2 ∂μ) ≤ V * h ^ 2 := by
    let i : Fin L := ⟨n, hn⟩
    simpa only [show n = i.val by rfl, eqJ] using hNoise i
  have out := auxError_secondMoment_le L.pos hC hB hV e I J K hbase hStep hi hk he hj
    (fun n hn => (hcross n hn).1) (fun n hn => (hcross n hn).2) hVstep j.val
    (Nat.le_of_lt_succ j.isLt)
  simpa only [e_eq] using out

end CompositionalNetwork
