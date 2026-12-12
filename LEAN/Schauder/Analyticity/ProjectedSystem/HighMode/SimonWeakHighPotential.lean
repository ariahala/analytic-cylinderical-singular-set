import Schauder.Geometry.Link.Jacobi.LinkSmoothJacobiUpperBound
import Schauder.Geometry.Link.Sobolev.LinkSchwartzRealNormalMultiplier
import Schauder.Analyticity.Deduction.SpineTraces.SimonSobolevAnalyticAngularJets
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationJacobiCLM

/-! # The zeroth-order Jacobi curvature term on the completed Sobolev scale -/

namespace Schauder.Analyticity
open Filter MeasureTheory Metric Module Set
open scoped ContDiff ENNReal InnerProductSpace SchwartzMap Topology
noncomputable section
variable {l d m : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)

open private linkSecondFormFrame_mem_normal from Schauder.Geometry.Link.Jacobi.LinkSmoothJacobiSection
open private exists_sobolev_extension combineNormalSections from Schauder.Analyticity.Deduction.SpineTraces.SimonSobolevAnalyticAngularJets

private def potentialSection (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A) :
    SmoothNormalSection A := by
  let B (a b : Fin d) := (A.exists_continuous_linkSecondFormFrame hs a b).choose
  let P (θ : Γ) : Vec d := ∑ a : Fin d, ∑ b : Fin d, ⟪B a b θ,(u.val θ).val⟫_ℝ • B a b θ
  have he (i : Fin A.count) (p : (A.param i).source) :
      P (A.param i p.val) = linkJacobiPotentialChart A i p.val (u.val (A.param i p.val)).val := by
    simp only [P,B,(A.exists_continuous_linkSecondFormFrame hs _ _).choose_spec.2 i p,
      linkJacobiPotentialChart_apply]
  have hn (θ : Γ) : P θ ∈ sphericalNormalFiber Γ θ := by
    obtain ⟨i,hi⟩ := A.covers θ
    let p : (A.param i).source := ⟨(A.param i).symm θ,(A.param i).map_target hi⟩
    have hx : A.param i p.val = θ := (A.param i).right_inv hi
    rw [← hx,he i p,linkJacobiPotentialChart_apply]
    exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (linkSecondFormFrame_mem_normal A i p a b)
  refine ⟨fun θ => ⟨P θ,hn θ⟩, fun i j => ?_⟩
  exact (((A.contDiffOn_linkJacobiPotentialChart hs i).of_le (by simp)).clm_apply
    (u.property i j)).congr (fun x hx => he i ⟨x,hx⟩)

private theorem potentialSection_chart (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A)
    (i : Fin A.count) (p : (A.param i).source) :
    ((potentialSection A hs u).val (A.param i p.val)).val =
      linkJacobiPotentialChart A i p.val (u.val (A.param i p.val)).val := by
  simp only [potentialSection, (A.exists_continuous_linkSecondFormFrame hs _ _).choose_spec.2 i p,
    linkJacobiPotentialChart_apply]

private theorem chart_multiplier_bound (m : ℕ)
    (hm : finrank ℝ (Vec l) < 2*(m:ℝ))
    (M : Vec l → Vec d →L[ℝ] Vec d) (hM : ContDiff ℝ ∞ M) (hK : HasCompactSupport M) :
    ∃ D ≥ (0:ℝ), ∀ z : 𝓢(Vec l, ComplexVec d), ∃ W : 𝓢(Vec l, ComplexVec d),
      (∀ x, W x = euclideanOfReal (M x (WithLp.toLp 2 (fun c => (z x c).re)))) ∧
      ‖SchwartzMap.toBesselPotentialSpaceCLM (m:ℝ) 2 W‖ ≤
        D * ‖SchwartzMap.toBesselPotentialSpaceCLM (m:ℝ) 2 z‖ := by
  obtain ⟨C,hC,h⟩ := exists_schwartz_realNormalMultiplier m hm M hM hK
  let π (c : Fin d) := (EuclideanSpace.proj c : ComplexVec d →L[ℂ] ℂ)
  let J (c : Fin d) := BesselPotentialSpace.postcomp (Vec l) (m:ℝ) 2 (π c)
  let K := ∑ c : Fin d, ‖J c‖
  have hpos : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨C*K,mul_nonneg hC hpos,fun z => ?_⟩
  let Z := SchwartzMap.toBesselPotentialSpaceCLM (m:ℝ) 2 z
  obtain ⟨W,hW,_,hN⟩ := h (fun c => z.postcompCLM (π c))
  refine ⟨W,hW, hN.trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hpos (norm_nonneg Z))).2
  intro c
  rw [SchwartzMap.toBesselPotentialSpaceCLM_postcompCLM]
  exact ((J c).le_opNorm Z).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => norm_nonneg (J j)) (Finset.mem_univ c)) (norm_nonneg Z))

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option maxSynthPendingDepth 5 in
private theorem potential_chart_patch_energy_upper (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (m : ℕ) (hm : finrank ℝ (Vec l) < 2*(m:ℝ))
    (i : Fin A.count) (x : Vec l) {r : ℝ} (hr : 0 < r)
    (hsource : closedBall x (8 * r) ⊆ (A.param i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : SmoothNormalSection A)
      (_hJacobi : ∀ p : (A.param i).source, (v.val ((A.param i) p.val)).val =
        linkJacobiPotentialChart A i p.val (u.val ((A.param i) p.val)).val)
      (U : LinkJetL2 A m)
      (_hU : ∀ t : LinkJetIndex A m, ∀ᵐ p ∂(volume : Measure (Vec l)),
        (U t) p = weightedJetComponent A u t p),
      (∑ j : Fin (m + 1), ∑ a : Fin j.val → Fin d,
        ∫⁻ p in ball x r, ENNReal.ofReal (Real.sqrt (linkChartMetric (A.param i) p).det *
          ‖linkFrameJet (A.param i) v.val j.val a p‖ ^ 2) ∂(volume : Measure (Vec l))) ≤
        ENNReal.ofReal (C * ‖U‖ ^ 2) := by
  let K := closedBall x (8 * r)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨φ, ψ, _, hφone, hφeq, hφ, hψeq, _, hnear, _, _⟩ :=
    exists_nested_schwartz_chart_cutoffs x hr
  have hφK : tsupport φ ⊆ K :=
    hφeq.subset.trans (closedBall_subset_closedBall (by linarith))
  have hψK : tsupport ψ ⊆ K :=
    hψeq.subset.trans (closedBall_subset_closedBall (by linarith))
  have hψ : HasCompactSupport ψ := by
    change IsCompact (tsupport ψ)
    rw [hψeq]
    exact isCompact_closedBall _ _
  have hball : ball x r ⊆ K :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  let χ (y : Vec l) := (φ y).re
  have hχ : tsupport χ ⊆ tsupport φ := closure_mono fun y hy h => hy (by simp [χ,h])
  let M (y : Vec l) := χ y • linkJacobiPotentialChart A i y
  have hM : ContDiff ℝ ∞ M :=
    (A.contDiffOn_linkJacobiPotentialChart hsphere i).contDiff_smul_of_tsupport_subset
      (A.param i).open_source (Complex.reCLM.contDiff.comp (φ.smooth ⊤)).contDiffOn (hχ.trans (hφK.trans hsource))
  have hcM : HasCompactSupport M :=
    hφ.of_isClosed_subset isClosed_closure ((tsupport_smul_subset_left _ _).trans hχ)
  obtain ⟨D,hD,hop⟩ := chart_multiplier_bound m hm M hM hcM
  obtain ⟨C, hC, hinput⟩ := A.exists_norm_sobolev_normalSection_chart_cutoff_le
    hsphere i m hK hsource ψ hψK
  obtain ⟨B, hB, houtput⟩ := A.exists_weighted_frame_energy_le_schwartz_chart_norm
    hsphere i m hK hsource
  refine ⟨B * (D * C) ^ 2, mul_nonneg hB (sq_nonneg _), ?_⟩
  intro u v hJacobi U hU
  obtain ⟨z, hz⟩ := A.exists_schwartz_normalSection_chart_cutoff i u ψ hψ (hψK.trans hsource)
  have heq (p : Vec l) (hp : p ∈ tsupport φ) :
      (⇑z : Vec l → ComplexVec d) =ᶠ[𝓝 p] fun q => euclideanOfReal (u.val (A.param i q)).val := by
    filter_upwards [hnear.filter_mono (nhds_le_nhdsSet hp)] with q hq
    rw [hz q, hq.1, one_smul]
  obtain ⟨w, hw, hbound⟩ := hop z
  have hgerm (p : Vec l) (hp : p ∈ ball x r) :
      (⇑w : Vec l → ComplexVec d) =ᶠ[𝓝 p] fun q => euclideanOfReal (v.val (A.param i q)).val := by
    filter_upwards [isOpen_ball.mem_nhds hp] with q hq
    have hone := hφone q (ball_subset_closedBall hq)
    have hqφ : q ∈ tsupport φ := subset_closure (show φ q ≠ 0 by rw [hone]; exact one_ne_zero)
    have hx := (heq q hqφ).eq_of_nhds
    rw [hw q]
    change euclideanOfReal ((χ q • linkJacobiPotentialChart A i q) _) = _
    rw [show χ q = 1 from by simp only [χ,hone,Complex.one_re],one_smul,hx, hJacobi ⟨q,hsource (hball hq)⟩]
    rfl
  have hnorm : ‖SchwartzMap.toBesselPotentialSpaceCLM (m : ℝ) 2 w‖ ≤ (D * C) * ‖U‖ :=
    hbound.trans (by simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (hinput u U hU z hz) hD)
  refine (houtput v w measurableSet_ball hball hgerm).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ B * ((D * C) * ‖U‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hB
    _ = _ := by rw [mul_pow, mul_assoc]

/-- The smooth Jacobi potential preserves angular Sobolev order. -/
private theorem exists_global_weakPotential_norm_le (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (m : ℕ) (hm : finrank ℝ (Vec l) < 2*(m:ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : SmoothNormalSection A,
      (∀ (i : Fin A.count) (p : (A.param i).source), (v.val ((A.param i) p.val)).val =
        linkJacobiPotentialChart A i p.val (u.val ((A.param i) p.val)).val) →
      Real.sqrt (linkSobolevNormSq A m v) ≤ C * Real.sqrt (linkSobolevNormSq A m u) := by
  obtain ⟨k, i, x, r, hCharts, hCover⟩ :=
    A.exists_finite_precompact_chart_ball_cover (by norm_num : (1 : ℝ) ≤ 8)
  have hBall (b : Fin k) : ball (x b) (r b) ⊆ (A.param (i b)).source :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall
      (by linarith [(hCharts b).1]))).trans (hCharts b).2
  choose B hB hPatch using fun b : Fin k =>
    potential_chart_patch_energy_upper A hsphere m hm (i b) (x b)
      (hCharts b).1 (hCharts b).2
  let Csq := ∑ b : Fin k, B b
  have hCsq : 0 ≤ Csq := Finset.sum_nonneg fun b _ => hB b
  refine ⟨Real.sqrt Csq, Real.sqrt_nonneg _, ?_⟩
  intro u v hJacobi
  obtain ⟨U, hU, _⟩ := exists_coherent_smoothLinkSobolev A hsphere u
  obtain ⟨V, hV, _⟩ := exists_coherent_smoothLinkSobolev A hsphere v
  let G := ‖(U m).val‖
  have hG : 0 ≤ G := norm_nonneg _
  have hCoverBound := A.ofReal_norm_sq_smoothLinkJet_le_sum_chart_ball_energies hsphere
    v (V m).val (hV m) i x r hBall hCover
  have hsq : ENNReal.ofReal (‖(V m).val‖ ^ 2) ≤ ENNReal.ofReal (Csq * G ^ 2) := by
    refine hCoverBound.trans ((Finset.sum_le_sum fun b _ =>
      hPatch b u v (hJacobi (i b)) (U m).val (hU m)).trans ?_)
    unfold Csq
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun b _ => mul_nonneg (hB b) (sq_nonneg G))]
  have hnorm : ‖(V m).val‖ ≤ Real.sqrt Csq * G := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hG)).mp
    rw [mul_pow, Real.sq_sqrt hCsq]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCsq (sq_nonneg G))).mp hsq
  rw [← norm_sq_smoothLinkJet A u (U m).val (hU m),
    ← norm_sq_smoothLinkJet A v (V m).val (hV m)]
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hnorm


/-- The Jacobi potential acts boundedly at the same Sobolev order. Its
smooth representatives are multiplication by the geometric second form term. -/
theorem exists_weakHighPotentialCLM (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (m : ℕ) (hm : finrank ℝ (Vec l) < 2*(m:ℝ)) :
    ∃ P : LinkSobolev A m →L[ℝ] LinkSobolev A m, ∀ u : SmoothNormalSection A,
      P (smoothLinkSobolev A hs m u) = smoothLinkSobolev A hs m (potentialSection A hs u) := by
  let : CompleteSpace (LinkSobolev A m) := isClosed_closure.completeSpace_coe
  obtain ⟨C,_,hC⟩ := exists_global_weakPotential_norm_le A hs m hm
  apply exists_sobolev_extension hs m (fun u => smoothLinkSobolev A hs m (potentialSection A hs u))
    (B := C)
  · intro u
    simp only [norm_smoothLinkSobolev]
    exact hC u _ (potentialSection_chart A hs u)
  · intro a b u w
    apply smoothLinkSobolev_linear_combination
    intro θ
    obtain ⟨i,hi⟩ := A.covers θ
    let x : (A.param i).source := ⟨(A.param i).symm θ,(A.param i).map_target hi⟩
    rw [← (show A.param i x.val = θ from (A.param i).right_inv hi)]
    apply Subtype.ext
    simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,potentialSection_chart A hs]
    exact map_add _ _ _ |>.trans (congrArg₂ (·+·) (map_smul _ _ _) (map_smul _ _ _))

end
end Schauder.Analyticity
