import CompositionalNetwork.CLT.NativeTrainingContinuousPaths
import CompositionalNetwork.CLT.NativePredictionPath

/-! Both exact truncated-depth state paths are continuous in the
original initialization vector, enabling their simultaneous probability law. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter
open scoped ENNReal NNReal

private theorem continuous_prod_of_uniform_training_time
    {A U E : Type*} [PseudoMetricSpace A] [PseudoMetricSpace U] [NormedAddCommGroup E]
    (f : A → U → E) (C : ℝ≥0) (hU : ∀ t, Continuous (f t))
    (hA : ∀ t r x, ‖f t x - f r x‖ ≤ (C : ℝ)*dist t r) :
    Continuous (fun q : A × U => f q.1 q.2) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ,hδ,hδb⟩ := Metric.continuousAt_iff.mp ((hU q.1).continuousAt (x := q.2)) (ε/2) (by positivity)
  let η : ℝ := min δ (ε/(2*((C : ℝ)+1)))
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨η,hη,?_⟩
  intro r hr
  have hp := Prod.dist_eq (x := r) (y := q)
  have hh₁ : dist r.1 q.1 < ε/(2*((C : ℝ)+1)) :=
    ((le_max_left _ _).trans_lt (hp ▸ hr)).trans_le (min_le_right _ _)
  have hh₂ : dist r.2 q.2 < δ :=
    ((le_max_right _ _).trans_lt (hp ▸ hr)).trans_le (min_le_left _ _)
  have hc : (C : ℝ) * dist r.1 q.1 < ε/2 := by
    have h' := (lt_div_iff₀ (by positivity : 0 < 2*((C:ℝ)+1))).mp hh₁
    nlinarith only [h',dist_nonneg (x := r.1) (y := q.1)]
  change dist (f r.1 r.2) (f q.1 q.2) < ε
  calc
    _ ≤ dist (f r.1 r.2) (f q.1 r.2)+dist (f q.1 r.2) (f q.1 q.2) := dist_triangle .. 
    _ < ε/2+ε/2 := add_lt_add ((dist_eq_norm _ _).trans_lt ((hA _ _ _).trans_lt hc)) (hδb hh₂)
    _ = ε := by ring

private theorem continuous_trainingToLp_of_compact_full_set
    {A U E : Type*} [PseudoMetricSpace A] [TopologicalSpace U] [MeasurableSpace U]
    [NormedAddCommGroup E] (ν : Measure U) [IsProbabilityMeasure ν] {S : Set U}
    (hS : IsCompact S) (hν : ∀ᵐ x ∂ν, x ∈ S) (f : A → U → E)
    (hC : Continuous (fun q : A × S => f q.1 q.2.1)) (hf : ∀ t, MemLp (f t) 2 ν) :
    Continuous (fun t => (hf t).toLp (f t)) := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let e : C(A × S,E) := ⟨_,hC⟩
  let g := e.curry
  let u (t : A) := (hf t).toLp (f t)
  change Continuous u
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have hε' : 0 < ε/2 := by positivity
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp (g.continuous.continuousAt (x := t)) (ε/2) hε'
  refine ⟨δ,hδ,?_⟩
  intro r hr
  have hsmall : ‖g r-g t‖ < ε/2 := by
    rw [← dist_eq_norm]; exact hnear hr
  have hd : ∀ᵐ x ∂ν, ‖(u r-u t) x‖ ≤ ε/2 := by
    filter_upwards [hν,Lp.coeFn_sub (u r) (u t),(hf r).coeFn_toLp,(hf t).coeFn_toLp]
      with x hx hs hxr hxt
    rw [hs,Pi.sub_apply,hxr,hxt]
    have hb := ContinuousMap.norm_coe_le_norm (g r-g t) (⟨x,hx⟩ : S)
    change ‖f r x-f t x‖ ≤ ‖g r-g t‖ at hb
    exact hb.trans hsmall.le
  rw [dist_eq_norm]
  have hb : ‖u r-u t‖ ≤ ε/2 := by
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hε'.le hd
  linarith

private theorem continuous_affinePath_from_jointClasses
    {A D E : Type*} [TopologicalSpace A] [TopologicalSpace D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℕ+) (u : A × D → Fin (L.val+1) → E)
    (hu : ∀ i, Continuous (fun q : A × D => u q i))
    (V : D → C(A × Depth,E))
    (hV : ∀ a t s, V a (t,s) = nativeTrainingDepthAffine L (u (t,a)) s) :
    Continuous V := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h : (Function.uncurry fun a x => V a x) =
      (fun x : D × (A × Depth) => nativeTrainingDepthAffine L (u (x.2.1,x.1)) x.2.2) :=
    funext fun x => hV x.1 x.2.1 x.2.2
  rw [h]
  have hπ : Continuous (fun x : D × (A × Depth) => ((x.2.1,x.1),x.2.2)) :=
    (((continuous_fst.comp continuous_snd).prodMk continuous_fst).prodMk
      (continuous_snd.comp continuous_snd))
  exact (nativeTrainingDepthAffine_continuous (E:=E) (A:=A×D) L u hu).comp hπ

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

set_option maxHeartbeats 1300000 in
/-- Joint continuity of the original adjoint Hilbert class in time and
all sampled labels. Compact support is used for L² continuity only;
the initial labels need not lie in any compact set. -/
theorem nativeTrainingAdjointClass_joint_continuous
    (L : ℕ+) (i : Fin (L.val+1)) :
    Continuous (fun ta : Icc (0:ℝ) T × (Fin L → Θ) =>
      nativeTrainingAdjointClass hρ h hReg N ta.1 L ta.2 i) := by
  let Time := Icc (0 : ℝ) T
  let A := Time × (Fin L → Θ)
  let hDiff : ∀ a, Differentiable ℝ (fun z => φ z a) := fun b =>
    hφ.differentiable_one.comp (differentiable_id.prodMk (differentiable_const (c:=b)))
  let s : Depth := ⟨llnDepthGrid L i,llnDepthGrid_mem_unitInterval L i⟩
  have hθ : Continuous (fun ta : A => N.trained L ta.1 ta.2) := N.trained_continuous L
  obtain ⟨_,_,Cp,_,_,hp,hTime⟩ := h.time_estimates hρ hReg
  let Cp' : ℝ≥0 := ⟨Cp,hp⟩
  have hcP (t : Time) : Continuous (fun xy : X × Z => p t s xy.1 xy.2) :=
    (actualGridDataContinuous h hReg t t.property L 0 hDiff i).2.1
  have hPc : Continuous (fun q : Time × ρ.support => p q.1 s q.2.1.1 q.2.1.2) :=
    continuous_prod_of_uniform_training_time (fun (t : Time) (xy : ρ.support) => p t s xy.1.1 xy.1.2) Cp'
      (fun t => (hcP t).comp continuous_subtype_val)
      (fun t r xy => by
        simpa [Real.dist_eq] using (hTime t t.property r r.property).2.2 s xy.1 xy.property)
  apply continuous_trainingToLp_of_compact_full_set ρ hρ ρ.support_mem_ae
    (fun (ta : A) (xy : X × Z) =>
      adjointGridFluctuation L V φ hDiff (N.trained L ta.1 ta.2) (p ta.1) i xy.1 xy.2) _
    (fun ta => (nativeGridFluctuation_memLp_of_compact hρ h hReg ta.1 L
      (N.trained L ta.1 ta.2) hDiff i 2).2)
  have q : Continuous (fun ts : A × ρ.support => ts.2.1) :=
    continuous_subtype_val.comp continuous_snd
  exact continuous_const.smul ((continuous_networkAdjoint_composed L hReg hDiff
    (hθ.comp continuous_fst) (V.continuous.comp (continuous_fst.comp q)) (continuous_snd.comp q) i).sub
    (hPc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 1500000 in
theorem continuous_nativeTrainingStatePaths_initialLabels
    (L : ℕ+) :
    Continuous (fun a : Fin L → Θ =>
      (nativeTrainingForwardPath hρ h hReg N L a,nativeTrainingAdjointPath hρ h hReg N L a)) := by
  apply Continuous.prodMk
  · apply continuous_affinePath_from_jointClasses (A:=Icc (0:ℝ) T) (D:=Fin L → Θ)
      (E:=ForwardDataHilbert ρ) L (fun ta => nativeTrainingForwardClass hρ h hReg N ta.1 L ta.2)
    · exact fun i => nativeTrainingForwardClass_joint_continuous hρ h hReg N L i
    · intro a t s
      rfl
  · apply continuous_affinePath_from_jointClasses (A:=Icc (0:ℝ) T) (D:=Fin L → Θ)
      (E:=AdjointDataHilbert ρ) L (fun ta => nativeTrainingAdjointClass hρ h hReg N ta.1 L ta.2)
    · exact fun i => nativeTrainingAdjointClass_joint_continuous hρ h hReg N L i
    · intro a t s
      rfl

private theorem nativeTrainingDepthAffine_depthOne
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℕ+) (u : Fin (L.val+1) → E) :
    nativeTrainingDepthAffine L u responseDepthOne = u (Fin.last L.val) := by
  unfold nativeTrainingDepthAffine
  have hweight (j : Fin L) : forcingWeight L j responseDepthOne = 1 :=
    forcingWeight_eq_one_of_right_le L j (llnDepthGrid_mem_unitInterval L j.succ).2
  simp_rw [hweight,one_smul]
  have ht := nativeTraining_prefix_sum L u (fun j => u j.succ-u j.castSucc) (u 0) rfl
    (fun _ => rfl) (Fin.last L.val)
  have he : (Finset.univ : Finset (Fin L)).filter (fun j => j.val < (Fin.last L.val).val) =
      Finset.univ := by
    ext j
    simp
  simpa only [he] using ht.symm

/-- The C.12 affine path terminal evaluates to precisely the canonical
Corollary 4.8 class, not merely an equivalent new construction. -/
theorem nativeTrainingForwardPath_depthOne_eq_terminal
    (L : ℕ+) (a : Fin L → Θ) (t : Icc (0:ℝ) T) :
    nativeTrainingForwardPath hρ h hReg N L a (t,responseDepthOne) =
      nativeTerminalPredictionPath hρ h hReg N L a t :=
  nativeTrainingDepthAffine_depthOne L _

end CompositionalNetwork.CLT
