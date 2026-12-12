import Schauder.Geometry.Link.Jacobi.LinkUniformGlobalJacobiEstimate

/-! The shifted Jacobi operator is bounded on the smooth geometric Sobolev scale. -/

namespace Schauder

open Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal LineDeriv SchwartzMap Topology

open private JacobiChartTerm jacobiChartOrder jacobiChartDirections jacobiChartCoefficient
  contDiffOn_jacobiChartCoefficient jacobiChartOrder_le_two shiftedJacobiChartLowerCoefficient
  contDiffOn_shiftedJacobiChartLowerCoefficient shiftedJacobiChart_schwartz_sum_eq
  from Schauder.Geometry.Link.Jacobi.LinkJacobiChartSymbol

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

set_option maxHeartbeats 400000 in
private theorem exists_norm_shiftedJacobi_chart_cutoff_le (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) (shift : ℝ) (m : ℕ)
    (φ : 𝓢(Vec l, ℂ)) (hφ : HasCompactSupport φ)
    (hφsource : tsupport φ ⊆ (A.param i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : SmoothNormalSection A) (z : 𝓢(Vec l, ComplexVec d)),
      (∀ y ∈ tsupport φ, (⇑z : Vec l → ComplexVec d) =ᶠ[𝓝 y]
        fun q => euclideanOfReal (u.val (A.param i q)).val) →
      ∃ w : 𝓢(Vec l, ComplexVec d),
        (∀ y (hy : y ∈ (A.param i).source), w y = φ y •
          euclideanOfReal (shift • (u.val (A.param i y)).val - linkJacobiAt A u i ⟨y, hy⟩)) ∧
        ‖SchwartzMap.toBesselPotentialSpaceCLM (m : ℝ) 2 w‖ ≤
          C * ‖SchwartzMap.toBesselPotentialSpaceCLM ((m + 2 : ℕ) : ℝ) 2 z‖ := by
  let b := shiftedJacobiChartLowerCoefficient A i shift
  let B (j : JacobiChartTerm l) (y : Vec l) := φ y • jacobiChartCoefficient A i b j y
  have hB (j : JacobiChartTerm l) (_ : j ∈ Finset.univ) : ContDiff ℝ ∞ (B j) := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ (A.param i).source
    · have hj := contDiffOn_jacobiChartCoefficient A i b
        (contDiffOn_shiftedJacobiChartLowerCoefficient A hsphere i shift) j
      exact (φ.smooth ⊤).contDiffAt.smul
        (hj.contDiffAt ((A.param i).open_source.mem_nhds hy))
    · have hys : y ∉ tsupport φ := fun h => hy (hφsource h)
      have hz : (⇑φ : Vec l → ℂ) =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hys
      have hzero : ContDiffAt ℝ ∞ (fun _ : Vec l => (0 : ComplexVec d →L[ℂ] ComplexVec d)) y :=
        contDiffAt_const
      apply hzero.congr_of_eventuallyEq
      filter_upwards [hz] with q hq
      change φ q • jacobiChartCoefficient A i b j q = 0
      rw [show φ q = 0 from hq, zero_smul]
  have hcompact (j : JacobiChartTerm l) (_ : j ∈ Finset.univ) : HasCompactSupport (B j) :=
    hφ.of_isClosed_subset isClosed_closure (tsupport_smul_subset_left _ _)
  have horder (j : JacobiChartTerm l) (_ : j ∈ Finset.univ) : jacobiChartOrder j ≤ 2 :=
    jacobiChartOrder_le_two j
  let a := (ClassicalSymbol.ofDifferentialSymbol 2 Finset.univ jacobiChartDirections B hB horder).toSymbol
  have ha : a.HasCompactSpatialSupport :=
    ClassicalSymbol.hasCompactSpatialSupport_toSymbol_ofDifferentialSymbol
      2 Finset.univ jacobiChartDirections B hB horder hcompact
  let s : ℝ := ((m + 2 : ℕ) : ℝ)
  let op := a.quantizeSobolev ha s
  refine ⟨‖op‖, norm_nonneg _, fun u z hEq => ?_⟩
  let w := (ha.hasCompactSupport_quantizeSchwartzValue z).toSchwartzMap
    (a.contDiff_quantizeSchwartzValue z)
  refine ⟨w, ?_, ?_⟩
  · intro y hy
    change quantizeSchwartzValue a.coefficient z y = _
    have hw : quantizeSchwartzValue a.coefficient z y = φ y • ∑ j : JacobiChartTerm l,
        jacobiChartCoefficient A i b j y (∂^{jacobiChartDirections j} z y) := by
      rw [ClassicalSymbol.quantizeSchwartzValue_ofDifferentialSymbol, Finset.smul_sum]
      simp only [B, smul_apply]
    rw [hw]
    by_cases hmem : y ∈ tsupport φ
    · rw [shiftedJacobiChart_schwartz_sum_eq A hsphere i shift u z ⟨y, hy⟩ (hEq y hmem)]
    · rw [image_eq_zero_of_notMem_tsupport hmem, zero_smul, zero_smul]
  · have hbound := op.le_opNorm (SchwartzMap.toBesselPotentialSpaceCLM s 2 z)
    change ‖a.quantizeSobolev ha s (SchwartzMap.toBesselPotentialSpaceCLM s 2 z)‖ ≤ _ at hbound
    rw [ha.quantizeSobolev_toBesselPotentialSpaceCLM] at hbound
    change ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 2) 2 w‖ ≤ _ at hbound
    have hs : s - 2 = (m : ℝ) := by simp [s, Nat.cast_add]
    have hnorm := congrArg (fun t : ℝ => ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 w‖) hs
    rw [hnorm] at hbound
    exact hbound

private theorem exists_chart_patch_shiftedJacobi_energy_upper (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (shift : ℝ) (m : ℕ)
    (i : Fin A.count) (x : Vec l) {r : ℝ} (hr : 0 < r)
    (hsource : closedBall x (8 * r) ⊆ (A.param i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : SmoothNormalSection A)
      (_hJacobi : ∀ p : (A.param i).source, (v.val ((A.param i) p.val)).val =
        shift • (u.val ((A.param i) p.val)).val - linkJacobiAt A u i p)
      (U : LinkJetL2 A (m + 2))
      (_hU : ∀ t : LinkJetIndex A (m + 2), ∀ᵐ p ∂(volume : Measure (Vec l)),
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
  obtain ⟨D, hD, hop⟩ := exists_norm_shiftedJacobi_chart_cutoff_le A hsphere i shift m φ hφ
    (hφK.trans hsource)
  obtain ⟨C, hC, hinput⟩ := A.exists_norm_sobolev_normalSection_chart_cutoff_le
    hsphere i (m + 2) hK hsource ψ hψK
  obtain ⟨B, hB, houtput⟩ := A.exists_weighted_frame_energy_le_schwartz_chart_norm
    hsphere i m hK hsource
  refine ⟨B * (D * C) ^ 2, mul_nonneg hB (sq_nonneg _), ?_⟩
  intro u v hJacobi U hU
  obtain ⟨z, hz⟩ := A.exists_schwartz_normalSection_chart_cutoff i u ψ hψ (hψK.trans hsource)
  have heq (p : Vec l) (hp : p ∈ tsupport φ) :
      (⇑z : Vec l → ComplexVec d) =ᶠ[𝓝 p] fun q => euclideanOfReal (u.val (A.param i q)).val := by
    filter_upwards [hnear.filter_mono (nhds_le_nhdsSet hp)] with q hq
    rw [hz q, hq.1, one_smul]
  obtain ⟨w, hw, hbound⟩ := hop u z heq
  have hgerm (p : Vec l) (hp : p ∈ ball x r) :
      (⇑w : Vec l → ComplexVec d) =ᶠ[𝓝 p] fun q => euclideanOfReal (v.val (A.param i q)).val := by
    filter_upwards [isOpen_ball.mem_nhds hp] with q hq
    have hq' := hsource (hball hq)
    rw [hw q hq', ← hJacobi ⟨q, hq'⟩, hφone q (ball_subset_closedBall hq), one_smul]
  have hnorm : ‖SchwartzMap.toBesselPotentialSpaceCLM (m : ℝ) 2 w‖ ≤ (D * C) * ‖U‖ :=
    hbound.trans (by simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (hinput u U hU z hz) hD)
  refine (houtput v w measurableSet_ball hball hgerm).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ B * ((D * C) * ‖U‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hB
    _ = _ := by rw [mul_pow, mul_assoc]

/-- On the smooth geometric Sobolev scale the shifted Jacobi operator loses at most two orders. -/
theorem LinkAtlas.exists_global_shiftedJacobi_norm_le (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (shift : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : SmoothNormalSection A,
      (∀ (i : Fin A.count) (p : (A.param i).source), (v.val ((A.param i) p.val)).val =
        shift • (u.val ((A.param i) p.val)).val - linkJacobiAt A u i p) →
      Real.sqrt (linkSobolevNormSq A m v) ≤ C * Real.sqrt (linkSobolevNormSq A (m + 2) u) := by
  obtain ⟨k, i, x, r, hCharts, hCover⟩ :=
    A.exists_finite_precompact_chart_ball_cover (by norm_num : (1 : ℝ) ≤ 8)
  have hBall (b : Fin k) : ball (x b) (r b) ⊆ (A.param (i b)).source :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall
      (by linarith [(hCharts b).1]))).trans (hCharts b).2
  choose B hB hPatch using fun b : Fin k =>
    exists_chart_patch_shiftedJacobi_energy_upper A hsphere shift m (i b) (x b)
      (hCharts b).1 (hCharts b).2
  let Csq := ∑ b : Fin k, B b
  have hCsq : 0 ≤ Csq := Finset.sum_nonneg fun b _ => hB b
  refine ⟨Real.sqrt Csq, Real.sqrt_nonneg _, ?_⟩
  intro u v hJacobi
  obtain ⟨U, hU, _⟩ := exists_coherent_smoothLinkSobolev A hsphere u
  obtain ⟨V, hV, _⟩ := exists_coherent_smoothLinkSobolev A hsphere v
  let G := ‖(U (m + 2)).val‖
  have hG : 0 ≤ G := norm_nonneg _
  have hCoverBound := A.ofReal_norm_sq_smoothLinkJet_le_sum_chart_ball_energies hsphere
    v (V m).val (hV m) i x r hBall hCover
  have hsq : ENNReal.ofReal (‖(V m).val‖ ^ 2) ≤ ENNReal.ofReal (Csq * G ^ 2) := by
    refine hCoverBound.trans ((Finset.sum_le_sum fun b _ =>
      hPatch b u v (hJacobi (i b)) (U (m + 2)).val (hU (m + 2))).trans ?_)
    unfold Csq
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun b _ => mul_nonneg (hB b) (sq_nonneg G))]
  have hnorm : ‖(V m).val‖ ≤ Real.sqrt Csq * G := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hG)).mp
    rw [mul_pow, Real.sq_sqrt hCsq]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCsq (sq_nonneg G))).mp hsq
  rw [← norm_sq_smoothLinkJet A u (U (m + 2)).val (hU (m + 2)),
    ← norm_sq_smoothLinkJet A v (V m).val (hV m)]
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hnorm

/-- One Sobolev operator bound works for every regular embedded atlas of the fixed link. -/
theorem exists_uniform_global_shiftedJacobi_norm_le
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (shift : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : LinkAtlas l Γ) (u v : SmoothNormalSection A),
      (∀ (i : Fin A.count) (p : (A.param i).source), (v.val ((A.param i) p.val)).val =
        shift • (u.val ((A.param i) p.val)).val - linkJacobiAt A u i p) →
      Real.sqrt (linkSobolevNormSq A m v) ≤ C * Real.sqrt (linkSobolevNormSq A (m + 2) u) := by
  classical
  by_cases h : Nonempty (LinkAtlas l Γ)
  · obtain ⟨B⟩ := h
    obtain ⟨C, hC, hB⟩ := B.exists_global_shiftedJacobi_norm_le hsphere shift m
    refine ⟨C, hC, ?_⟩
    intro A u v hJacobi
    let uB := A.rechartSmoothNormalSection B u
    let vB := A.rechartSmoothNormalSection B v
    have hJacobiB (j : Fin B.count) (q : (B.param j).source) :
        (vB.val ((B.param j) q.val)).val =
          shift • (uB.val ((B.param j) q.val)).val - linkJacobiAt B uB j q := by
      let θ : Γ := (B.param j) q.val
      obtain ⟨i, hi⟩ := A.covers θ
      let p : (A.param i).source :=
        ⟨(A.param i).symm θ, (A.param i).map_target hi⟩
      have he : (A.param i) p.val = (B.param j) q.val := (A.param i).right_inv hi
      calc
        _ = (v.val ((A.param i) p.val)).val :=
          congrArg (fun θ : Γ => (v.val θ).val) he.symm
        _ = shift • (u.val ((A.param i) p.val)).val - linkJacobiAt A u i p := hJacobi i p
        _ = _ := A.shiftedJacobiAt_eq_for_other_atlas B hsphere u i j p q he shift
    rw [A.linkSobolevNormSq_eq_for_other_atlas B hsphere u (m + 2),
      A.linkSobolevNormSq_eq_for_other_atlas B hsphere v m]
    exact hB uB vB hJacobiB
  · exact ⟨0, le_rfl, fun A => (h ⟨A⟩).elim⟩

end

end Schauder
