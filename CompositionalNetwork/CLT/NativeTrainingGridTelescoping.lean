import CompositionalNetwork.CLT.NativeResponseGridRows
import CompositionalNetwork.CLT.NativeTrainingForcingIncrement
import CompositionalNetwork.CLT.NativeTrainingAdjointClass

/-! Exact native finite state boundary and telescoping equations, subtracting
the original shared forcing at each true layer span. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators

variable {E : Type*} [AddCommGroup E]

/-- Accumulate true left increments, with the paper's strict prefix. -/
theorem nativeTraining_prefix_sum (L : ℕ+) (g : Fin (L.val+1) → E) (B : Fin L → E) (g₀ : E)
    (hz : g 0 = g₀)
    (h : ∀ j, g j.succ-g j.castSucc = B j) :
    ∀ i : Fin (L.val+1), g i = g₀+∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => j.val < i.val), B j := by
  classical
  intro i
  induction i using Fin.induction with
  | zero => simpa using hz
  | succ j ih =>
    have hs : (Finset.univ : Finset (Fin L)).filter (fun i => i.val < j.succ.val) =
        insert j ((Finset.univ : Finset (Fin L)).filter (fun i => i.val < j.castSucc.val)) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.val_castSucc,
        Fin.val_succ,Fin.ext_iff]
      omega
    rw [hs,Finset.sum_insert (by simp),← h j]
    abel_nf
    rw [ih]
    abel

/-- Accumulate true backward increments. The summands have outgoing
evaluation row j+1 even though the first index here is the incoming j. -/
theorem nativeTraining_suffix_sum (L : ℕ+) (v : Fin (L.val+1) → E) (B : Fin L → E) (v₁ : E)
    (hz : v (Fin.last L.val) = v₁)
    (h : ∀ j, v j.castSucc-v j.succ = B j) :
    ∀ i : Fin (L.val+1), v i = v₁+∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => i.val ≤ j.val), B j := by
  classical
  intro i
  induction i using Fin.reverseInduction with
  | last =>
    have he : (Finset.univ : Finset (Fin L)).filter (fun j => (Fin.last L.val).val ≤ j.val) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact (not_le_of_gt j.isLt) (Finset.mem_filter.mp hj).2
    rw [he,Finset.sum_empty,add_zero,hz]
  | cast j ih =>
    have hs : (Finset.univ : Finset (Fin L)).filter (fun i => j.castSucc.val ≤ i.val) =
        insert j ((Finset.univ : Finset (Fin L)).filter (fun i => j.succ.val ≤ i.val)) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.val_castSucc,
        Fin.val_succ,Fin.ext_iff]
      omega
    rw [hs,Finset.sum_insert (by simp),← h j]
    abel_nf
    rw [ih]
    abel

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] [ProperSpace Θ]
variable {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
  {V : X →L[ℝ] Z} {φ : Z → Θ → Z} {hφ : ContDiff ℝ 1 (Function.uncurry φ)}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
  (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
  {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
  (N : NativeFluctuationFamily T ρ hρ V φ hφ z p)

set_option maxHeartbeats 1000000 in
/-- Physical L² realization of exactly the two finite boundaries (213). -/
theorem nativeTrainingDataClass_boundaries (m : PhysicalResponseModel T ρ φ μ₀ μ z p)
    (t : Icc (0 : ℝ) T) (L : ℕ+) (a : Fin L → Θ) :
    nativeTrainingForwardClass hρ h hReg N t L a 0 = 0 ∧
    nativeTrainingAdjointClass hρ h hReg N t L a (Fin.last L.val) =
      m.coeff.J (nativeTrainingForwardClass hρ h hReg N t L a (Fin.last L.val)) := by
  let g := nativeTrainingForwardClass hρ h hReg N t L a
  let v := nativeTrainingAdjointClass hρ h hReg N t L a
  let hDiff : ∀ a, Differentiable ℝ (fun z => φ z a) := fun b =>
    hφ.differentiable_one.comp (differentiable_id.prodMk (differentiable_const (c:=b)))
  let gr := forwardGridFluctuation L V φ (N.trained L t a) (z t)
  let vr := adjointGridFluctuation L V φ hDiff (N.trained L t a) (p t)
  have hg (i : Fin (L.val+1)) : g i =ᵐ[ρ.map Prod.fst] gr i := MemLp.coeFn_toLp _
  have hv (i : Fin (L.val+1)) : v i =ᵐ[ρ] fun xy => vr i xy.1 xy.2 := MemLp.coeFn_toLp _
  let i : Fin (L.val+1) := Fin.last L.val
  change g 0=0 ∧ v i=m.coeff.J (g i)
  constructor
  · apply Lp.ext
    filter_upwards [hg 0,Lp.coeFn_zero (E := Z) (p := 2) (μ := ρ.map Prod.fst)] with x hx h₀
    rw [hx,h₀,Pi.zero_apply]
    exact forwardGridFluctuation_zero h t t.property L (N.trained L t a) x
  · rw [m.terminal_lift]
    apply Lp.ext
    have hg' : (fun xy : X × Z => g i xy.1) =ᵐ[ρ] (fun xy => gr i xy.1) :=
      (hg i).comp_tendsto (Measure.tendsto_ae_map measurable_fst.aemeasurable)
    filter_upwards [hv i,hg',terminalDataLift_ae_apply ρ (g i)] with xy hV hG hJ
    rw [hV,hJ,hG]
    exact adjointGridFluctuation_terminal h t t.property L (N.trained L t a) hDiff xy.1 xy.2

end CompositionalNetwork.CLT

