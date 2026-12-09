import CompositionalNetwork.LLN.AdjointAverage
import CompositionalNetwork.CLT.SharpFluctuationCellDefects
import CompositionalNetwork.CLT.FluctuationForwardStability
import CompositionalNetwork.CLT.FluctuationAdjointStability
import CompositionalNetwork.CLT.ActualProfileDataModuli
import CompositionalNetwork.CLT.ProfileSecants
import CompositionalNetwork.ContinuumFiniteMoment

/-! Original C.12 depth-cell errors, retaining the additional square-root
factor from the exact cell-rescaling instead of the weaker C.9 estimate. -/
namespace CompositionalNetwork
open MeasureTheory Set Filter
open scoped NNReal

variable {X Z Θ : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable [MeasurableSpace (Z →L[ℝ] Z)] [BorelSpace (Z →L[ℝ] Z)]
  [SecondCountableTopology (Z →L[ℝ] Z)]

/-- Uniform actual C.12 forward/adjoint depth-defect constants; all bounds
are pointwise on the original data support and simultaneous in depth. -/
theorem actual_fluctuation_sharp_depthDefects
    {T : ℝ} (hT : 0 ≤ T) {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ]
    (hρ : IsCompact ρ.support) {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀] (hMom : InitialPathMoment μ₀)
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p) :
    ∃ DF DP DD M : ℝ, 0 ≤ DF ∧ 0 ≤ DP ∧ 0 ≤ DD ∧ 0 ≤ M ∧
    ∀ t ∈ Icc (0:ℝ) T,
      (∀ s : Depth, ∀ xy ∈ ρ.support, ‖p t s xy.1 xy.2‖ ≤ M) ∧
      ∀ (L : ℕ+) (j : Fin L),
      (∀ x ∈ (ρ.map Prod.fst).support,
        ‖forwardRawGridDefect L φ (μ t) (z t) j x‖ ≤ (Real.sqrt (L.val:ℝ))⁻¹*((L.val:ℝ)⁻¹*DF)) ∧
      (∀ xy ∈ ρ.support,
        ‖p t (llnDepthGrid L j.succ) xy.1 xy.2 -
            p t (llnDepthGrid L j.castSucc) xy.1 xy.2‖ ≤ (L.val:ℝ)⁻¹*DP ∧
        ‖adjointRawGridDefect L φ (μ t) (z t) (p t) j xy.1 xy.2‖ ≤ (Real.sqrt (L.val:ℝ))⁻¹*((L.val:ℝ)⁻¹*DD)) := by
  obtain ⟨CZ, CP, M, hCZ, hCP, hM, hData⟩ := h.data_profiles_depth_time_moduli hρ hReg
  obtain ⟨A,hA,hMom⟩ := h.depthMoment_of_regularResidual hT hρ hMom K hReg
  let F := (K:ℝ)*(CZ+Real.sqrt A)
  let J := F*M+(K:ℝ)*CP
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  refine ⟨F,CP,J,M,hF,hCP,hJ,hM,?_⟩
  intro t ht
  letI : IsProbabilityMeasure (μ t) := h.isProbabilityMeasure ⟨t,ht⟩
  have hZ (s : Depth) : Continuous (fun x : X => z t s x) :=
    continuumForward_continuous_data (μ t) K hReg.state_lipschitz hReg.parameter_lipschitz
      hReg.zero (h.forward t ht) s
  have hP (s : Depth) : Continuous (fun xy : X × Z => p t s xy.1 xy.2) :=
    continuumAdjoint_continuous_data (μ t) K hReg.state_lipschitz hReg.parameter_lipschitz
      hReg.zero hReg.statePartial_state_lipschitz hReg.statePartial_parameter_lipschitz hReg.state_bound
      (h.forward t ht) (h.adjoint t ht) (finiteSolution_profile_bounds h K hReg t ht).2 s
  have hp (s : Depth) : ∀ xy ∈ ρ.support, ‖p t s xy.1 xy.2‖ ≤ M :=
    norm_le_on_support_of_ae ρ (hP s) ((hData t ht t ht s s).2.mono (fun _ hz => hz.2))
  have hzs (s r : Depth) : ∀ x ∈ (ρ.map Prod.fst).support,
      ‖z t s x-z t r x‖ ≤ CZ*|(s:ℝ)-(r:ℝ)| :=
    norm_le_on_support_of_ae (ρ.map Prod.fst) ((hZ s).sub (hZ r))
      (by simpa only [sub_self,abs_zero,zero_add] using (hData t ht t ht s r).1)
  have hps (s r : Depth) : ∀ xy ∈ ρ.support,
      ‖p t s xy.1 xy.2-p t r xy.1 xy.2‖ ≤ CP*|(s:ℝ)-(r:ℝ)| :=
    norm_le_on_support_of_ae ρ ((hP s).sub (hP r))
      (by simpa only [sub_self,abs_zero,zero_add] using
        (hData t ht t ht s r).2.mono (fun _ hq => hq.1))
  have hIF (s : Depth) (w : Z) : Integrable (fun γ : ParameterPath Θ => φ w (γ s)) (μ t) := by
    apply Integrable.of_bound
      (((hReg.parameter_lipschitz w).continuous.comp (continuous_eval_const s)).aestronglyMeasurable)
      ((K:ℝ)*‖w‖)
    exact Eventually.of_forall fun γ => by
      simpa only [hReg.zero (γ s),sub_zero] using (hReg.state_lipschitz (γ s)).norm_sub_le w 0
  have hSec (s r : Depth) (w w' : Z) :
      ‖averagedResidual φ (μ t) s w-averagedResidual φ (μ t) r w'‖ ≤
          (K:ℝ)*(‖w-w'‖+Real.sqrt A*|(s:ℝ)-(r:ℝ)|) ∧
      ‖averagedStateJacobian φ (μ t) s w-averagedStateJacobian φ (μ t) r w'‖ ≤
          (K:ℝ)*(‖w-w'‖+Real.sqrt A*|(s:ℝ)-(r:ℝ)|) := by
    obtain ⟨hId,hIds,hBs⟩ := depthMoment_bochner_of_lintegral s r hA (hMom t ht s r)
    refine ⟨?_,norm_averagedStateJacobian_sub_le_of_pathMoment (μ t) K hReg s r w w'
      (by positivity) hId hIds hBs⟩
    let q (γ : ParameterPath Θ) := dist (γ s) (γ r)
    have hc := integral_norm_sub_mean_sq hId (by simpa only [Real.norm_eq_abs,sq_abs] using hIds)
    have hv : 0 ≤ ∫ γ, ‖q γ-∫ a, q a ∂μ t‖^2 ∂μ t :=
      integral_nonneg fun _ => sq_nonneg _
    have he : (∫ γ, ‖q γ-∫ a, q a ∂μ t‖^2 ∂μ t) =
        (∫ γ, q γ^2 ∂μ t)-(∫ γ, q γ ∂μ t)^2 := by
      simpa only [q,Real.norm_eq_abs,sq_abs] using hc.2
    rw [he] at hv
    have hD := le_of_sq_le_sq ((sub_nonneg.mp hv).trans hBs) (by positivity :
       0 ≤ Real.sqrt A*|(s:ℝ)-(r:ℝ)|)
    have hd : Integrable (fun γ : ParameterPath Θ => ‖γ s-γ r‖) (μ t) := by
      simpa only [dist_eq_norm] using hId
    have hI := norm_integral_two_input_sub_le (μ t) hReg.state_lipschitz hReg.parameter_lipschitz
      w w' (fun γ : ParameterPath Θ => γ s) (fun γ => γ r) (hIF s w) (hIF r w') hd
    apply hI.trans
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (by simpa only [q,dist_eq_norm] using hD))
      K.coe_nonneg
  have hZF (x : X) (hx : x ∈ (ρ.map Prod.fst).support) :
      ∀ r ∈ unitInterval, ∀ s ∈ unitInterval,
        ‖fluctuationForwardDrift φ (μ t) (z t) r x -
          fluctuationForwardDrift φ (μ t) (z t) s x‖ ≤ F*|r-s| := by
    intro r hr s hs
    rw [fluctuationForwardDrift,fluctuationForwardDrift,projIcc_of_mem zero_le_one hr,
      projIcc_of_mem zero_le_one hs]
    refine ((hSec ⟨r,hr⟩ ⟨s,hs⟩ _ _).1.trans ?_)
    calc
      _ ≤ (K:ℝ)*(CZ*|r-s|+Real.sqrt A*|r-s|) :=
        mul_le_mul_of_nonneg_left (add_le_add (hzs ⟨r,hr⟩ ⟨s,hs⟩ x hx) le_rfl) K.coe_nonneg
      _ = _ := by dsimp [F]; ring
  have hPJ (xy : X × Z) (hxy : xy ∈ ρ.support) :
      ∀ r ∈ unitInterval, ∀ s ∈ unitInterval,
        ‖fluctuationAdjointDrift φ (μ t) (z t) (p t) r xy.1 xy.2 -
          fluctuationAdjointDrift φ (μ t) (z t) (p t) s xy.1 xy.2‖ ≤ J*|r-s| := by
    intro r hr s hs
    have hx : xy.1 ∈ (ρ.map Prod.fst).support := by
      rw [Measure.support_eq_forall_isOpen]
      intro U hUx hU
      rw [Measure.map_apply measurable_fst hU.measurableSet]
      exact (Measure.mem_support_iff_forall _).mp hxy _ ((hU.preimage continuous_fst).mem_nhds hUx)
    rw [fluctuationAdjointDrift,fluctuationAdjointDrift,projIcc_of_mem zero_le_one hr,
      projIcc_of_mem zero_le_one hs]
    let A := averagedStateJacobian φ (μ t) ⟨r,hr⟩ (z t r xy.1)
    let B := averagedStateJacobian φ (μ t) ⟨s,hs⟩ (z t s xy.1)
    let u := p t r xy.1 xy.2
    let v := p t s xy.1 xy.2
    have hAB : ‖A-B‖ ≤ F*|r-s| := ((hSec ⟨r,hr⟩ ⟨s,hs⟩ _ _).2.trans
      ((mul_le_mul_of_nonneg_left (add_le_add (hzs ⟨r,hr⟩ ⟨s,hs⟩ xy.1 hx) le_rfl)
        K.coe_nonneg).trans_eq (by dsimp [F]; ring)))
    have hB : ‖B‖ ≤ (K:ℝ) := continuumJacobian_norm_le φ _ hReg.state_bound _ _
    change ‖A.adjoint u-B.adjoint v‖ ≤ _
    rw [show A.adjoint u-B.adjoint v = (A-B).adjoint u+B.adjoint (u-v) by
      simp only [map_sub,ContinuousLinearMap.sub_apply]; abel]
    have hAu : ‖(A-B).adjoint u‖ ≤ (F*|r-s|)*M := by
      apply ((A-B).adjoint.le_opNorm _).trans
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul hAB (hp ⟨r,hr⟩ xy hxy) (norm_nonneg _) (by positivity)
    have hBv : ‖B.adjoint (u-v)‖ ≤ (K:ℝ)*(CP*|r-s|) := by
      apply (B.adjoint.le_opNorm _).trans
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul hB (hps ⟨r,hr⟩ ⟨s,hs⟩ xy hxy) (norm_nonneg _) K.coe_nonneg
    exact ((norm_add_le _ _).trans (add_le_add hAu hBv)).trans_eq (by dsimp [J]; ring)
  refine ⟨hp,?_⟩
  intro L j
  let r : Depth := ⟨llnDepthGrid L j.castSucc,llnDepthGrid_mem_unitInterval L j.castSucc⟩
  let s : Depth := ⟨llnDepthGrid L j.succ,llnDepthGrid_mem_unitInterval L j.succ⟩
  have hr : projIcc 0 1 zero_le_one (llnDepthGrid L j.castSucc) = layerDepth L j :=
    projIcc_of_mem zero_le_one r.property
  refine ⟨?_,?_⟩
  · intro x hx
    simpa only [forwardRawGridDefect,fluctuationForwardDrift,hr] using
      norm_scaledFluctuationCellDefect_sharp L (fun s => fluctuationForwardDrift φ (μ t) (z t) s x)
        hF (hZF x hx) j
  · intro xy hxy
    refine ⟨?_,?_⟩
    · have hh := hps s r xy hxy
      change _ ≤ CP*|llnDepthGrid L j.succ-llnDepthGrid L j.castSucc| at hh
      rw [llnDepthGrid_succ_sub_castSucc, abs_of_nonneg (by positivity)] at hh
      exact hh.trans_eq (mul_comm _ _)
    · simpa only [adjointRawGridDefect,fluctuationAdjointDrift,hr] using
        norm_scaledFluctuationCellDefect_sharp L (fun s => fluctuationAdjointDrift φ (μ t) (z t) (p t) s xy.1 xy.2)
          hJ (hPJ xy hxy) j

end CompositionalNetwork
