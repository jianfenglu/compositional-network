import CompositionalNetwork.CLT.NativeTrainingAdjointClass
import CompositionalNetwork.LLN.FiniteTrajectoryProfiles
import Mathlib.Topology.CompactOpen

/-! Actual fixed-width L² time continuity, obtained from joint continuity
on the compact data support rather than uniform differentiability of a
representative. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter
open scoped ENNReal NNReal

private theorem continuous_prod_of_uniform_first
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

private theorem continuous_toLp_of_compact_full_set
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
theorem nativeTrainingDataClasses_continuous
    (L : ℕ+) (a : Fin L → Θ) (i : Fin (L.val+1)) :
    Continuous (fun t => nativeTrainingForwardClass hρ h hReg N t L a i) ∧
    Continuous (fun t => nativeTrainingAdjointClass hρ h hReg N t L a i) := by
  let Time := Icc (0 : ℝ) T
  let S := Prod.fst '' ρ.support
  have hS : IsCompact S := hρ.image continuous_fst
  have hSm : MeasurableSet S := hS.isClosed.measurableSet
  have hSae : ∀ᵐ x ∂ρ.map Prod.fst, x ∈ S := (ae_map_iff measurable_fst.aemeasurable hSm).2
    (Filter.Eventually.mono (show ∀ᵐ xy ∂ρ, xy ∈ ρ.support from ρ.support_mem_ae)
      (fun xy hxy => ⟨xy,hxy,rfl⟩))
  letI : IsProbabilityMeasure (ρ.map Prod.fst) := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  let hDiff : ∀ a, Differentiable ℝ (fun z => φ z a) := fun b =>
    hφ.differentiable_one.comp (differentiable_id.prodMk (differentiable_const (c:=b)))
  let s : Depth := ⟨llnDepthGrid L i,llnDepthGrid_mem_unitInterval L i⟩
  have hθ : Continuous (fun t : Time => N.trained L t a) :=
    (N.trained_continuous L).comp (continuous_id.prodMk continuous_const)
  obtain ⟨_,Cz,Cp,_,hz,hp,hTime⟩ := h.time_estimates hρ hReg
  let Cz' : ℝ≥0 := ⟨Cz,hz⟩
  let Cp' : ℝ≥0 := ⟨Cp,hp⟩
  have hcZ (t : Time) : Continuous (fun x => z t s x) :=
    (actualGridDataContinuous h hReg t t.property L (N.trained L t a) hDiff i).1
  have hcP (t : Time) : Continuous (fun xy : X × Z => p t s xy.1 xy.2) :=
    (actualGridDataContinuous h hReg t t.property L (N.trained L t a) hDiff i).2.1
  have hZc : Continuous (fun q : Time × S => z q.1 s q.2.1) :=
    continuous_prod_of_uniform_first (fun (t : Time) (x : S) => z t s x.1) Cz'
      (fun t => (hcZ t).comp continuous_subtype_val)
      (fun t r x => by
        simpa [Real.dist_eq] using (hTime t t.property r r.property).2.1 s x.1)
  have hPc : Continuous (fun q : Time × ρ.support => p q.1 s q.2.1.1 q.2.1.2) :=
    continuous_prod_of_uniform_first (fun (t : Time) (xy : ρ.support) => p t s xy.1.1 xy.1.2) Cp'
      (fun t => (hcP t).comp continuous_subtype_val)
      (fun t r xy => by
        simpa [Real.dist_eq] using (hTime t t.property r r.property).2.2 s xy.1 xy.property)
  constructor
  · apply continuous_toLp_of_compact_full_set (ρ.map Prod.fst) hS hSae
      (fun t : Time => forwardGridFluctuation L V φ (N.trained L t a) (z t) i) _ 
      (fun t => (nativeGridFluctuation_memLp_of_compact hρ h hReg t L (N.trained L t a) hDiff i 2).1)
    exact continuous_const.smul ((continuous_forwardState_composed L hReg
      (hθ.comp continuous_fst) (V.continuous.comp (continuous_subtype_val.comp continuous_snd)) i).sub hZc)
  · apply continuous_toLp_of_compact_full_set ρ hρ ρ.support_mem_ae
      (fun (t : Time) (xy : X × Z) => adjointGridFluctuation L V φ hDiff (N.trained L t a) (p t) i xy.1 xy.2) _
      (fun t => (nativeGridFluctuation_memLp_of_compact hρ h hReg t L (N.trained L t a) hDiff i 2).2)
    have q : Continuous (fun ts : Time × ρ.support => ts.2.1) :=
      continuous_subtype_val.comp continuous_snd
    exact continuous_const.smul ((continuous_networkAdjoint_composed L hReg hDiff
      (hθ.comp continuous_fst) (V.continuous.comp (continuous_fst.comp q)) (continuous_snd.comp q) i).sub hPc)

end CompositionalNetwork.CLT

