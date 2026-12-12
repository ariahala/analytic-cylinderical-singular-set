import Schauder.Analyticity.Foundations.SharedAnalysis.ChartBesselPointwiseEvaluation
import Schauder.Analyticity.Deduction.SpineTraces.SimonSobolevAnalyticAngularJets
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationMixedSummands
import Schauder.Analysis.Holder.CylinderHolderContraction
import Schauder.Geometry.Link.Sobolev.LinkChartCutoffSobolevUpper
import TauCeti.Analysis.Sobolev.BesselPotential.Operator
import TauCeti.Analysis.Sobolev.BesselPotential.Postcomp

/-! # Sobolev coordinates of the divided height in a link chart -/

namespace Schauder.Analyticity

open Filter MeasureTheory Set
open scoped BesselPotentialSpace ENNReal LineDeriv NNReal SchwartzMap Topology

open private combineNormalSections exists_sobolev_extension
  from Schauder.Analyticity.Deduction.SpineTraces.SimonSobolevAnalyticAngularJets

noncomputable section

variable {l d n s k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option maxHeartbeats 600000 in
/-- Each complex scalar component of a cutoff normal section extends
continuously from the link Sobolev space to the Euclidean chart Sobolev space. -/
theorem exists_chartHeightCoordinateCLM
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count)
    {K : Set (Vec l)} (hK : IsCompact K) (hKi : K ⊆ (A.param i).source)
    (χ : 𝓢(Vec l, ℂ)) (hχ : tsupport χ ⊆ K) (L : ComplexVec d →L[ℂ] ℂ) :
    ∃ T : LinkSobolev A s →L[ℝ] H^{(s : ℝ)}(Vec l),
      ∀ u : SmoothNormalSection A, ∃ z : 𝓢(Vec l, ℂ),
        T (smoothLinkSobolev A hsphere s u) = SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2 z ∧
        ∀ x, z x = L (χ x • euclideanOfReal (u.val (A.param i x)).val) := by
  have hc : HasCompactSupport χ := hK.of_isClosed_subset (isClosed_tsupport χ) hχ
  choose z hz using fun u : SmoothNormalSection A =>
    A.exists_schwartz_normalSection_chart_cutoff i u χ hc (hχ.trans hKi)
  obtain ⟨C, _, hLocal⟩ :=
    A.exists_norm_sobolev_normalSection_chart_cutoff_le hsphere i s hK hKi χ hχ
  let P := BesselPotentialSpace.postcomp (Vec l) (s : ℝ) 2 L
  let Q : 𝓢(Vec l, ComplexVec d) →L[ℝ] H^{(s : ℝ)}(Vec l) :=
    ((SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2).restrictScalars ℝ).comp
      ((SchwartzMap.postcompCLM L).restrictScalars ℝ)
  let f (u : SmoothNormalSection A) := Q (z u)
  have hbound u : ‖f u‖ ≤ (‖P‖ * C) * ‖smoothLinkSobolev A hsphere s u‖ := by
    change ‖SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2 ((z u).postcompCLM L)‖ ≤ _
    rw [SchwartzMap.toBesselPotentialSpaceCLM_postcompCLM]
    calc
      _ ≤ ‖P‖ * ‖SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2 (z u)‖ := P.le_opNorm _
      _ ≤ ‖P‖ * (C * ‖smoothLinkSobolev A hsphere s u‖) :=
        mul_le_mul_of_nonneg_left
          (hLocal u _ (ae_smoothLinkSobolev A hsphere u) (z u) (hz u)) P.opNorm_nonneg
      _ = _ := (mul_assoc _ _ _).symm
  have hlinear a b u v : f (combineNormalSections a b u v) = a • f u + b • f v := by
    have h : z (combineNormalSections a b u v) = a • z u + b • z v := by
      ext1 x
      simp only [add_apply, smul_apply, hz]
      change χ x • euclideanOfRealCLM d (a • (u.val (A.param i x)).val +
          b • (v.val (A.param i x)).val) =
        a • (χ x • euclideanOfRealCLM d (u.val (A.param i x)).val) +
          b • (χ x • euclideanOfRealCLM d (v.val (A.param i x)).val)
      rw [map_add, map_smul, map_smul, smul_add, smul_comm (χ x) a, smul_comm (χ x) b]
    simp only [f, h, map_add]
    rw [Q.map_smul a (z u), Q.map_smul b (z v)]
    rfl
  obtain ⟨T, hT⟩ := exists_sobolev_extension hsphere s f hbound hlinear
  exact ⟨T, fun u => ⟨(z u).postcompCLM L, hT u, fun x => by
    rw [SchwartzMap.postcompCLM_apply, hz]⟩⟩

private theorem chartBesselPointEvalL_toSchwartz
    (hs : (Module.finrank ℝ (Vec l) : ℝ) < 2 * (s : ℝ))
    (z : 𝓢(Vec l, ℂ)) (x : Vec l) :
    chartBesselPointEvalL hs (Nat.cast_nonneg s) x
      (SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2 z) = z x := by
  refine chartBesselPointEvalL_eq_of_ae_eq_on hs (Nat.cast_nonneg s)
    isOpen_univ z.continuous.continuousOn ?_ (mem_univ x)
  apply ae_restrict_of_ae
  rw [BesselPotentialSpace.inclusionLp_toBesselPotentialSpaceCLM]
  exact z.coeFn_toLp 2

private def chartDirectionCLM {t u : ℝ} (h : t + 1 = u) (v : Vec l) :
    H^{u}(Vec l) →L[ℂ] H^{t}(Vec l) := h ▸
  BesselPotentialSpace.lineDerivCLM (p := 2) (by norm_num) (by simp) v

private theorem chartDirectionCLM_toSchwartz {t u : ℝ} (h : t + 1 = u) (v : Vec l)
    (z : 𝓢(Vec l, ℂ)) :
    chartDirectionCLM h v (SchwartzMap.toBesselPotentialSpaceCLM u 2 z) =
      SchwartzMap.toBesselPotentialSpaceCLM t 2 (∂_{v} z) := by
  subst u
  apply BesselPotentialSpace.toDistrCLM_injective
  simp only [chartDirectionCLM, BesselPotentialSpace.toDistrCLM_apply,
    BesselPotentialSpace.toDistr_lineDerivCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM]
  exact TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq z v

/-- On the plateau of the cutoff, evaluation returns the exact scalar
coordinate of the smooth height divided by the cylinder radius. -/
theorem exists_dividedChartHeightCoordinateCLM
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count)
    (hs : (Module.finrank ℝ (Vec l) : ℝ) < 2 * (s : ℝ))
    {K : Set (Vec l)} (hK : IsCompact K) (hKi : K ⊆ (A.param i).source)
    (χ : 𝓢(Vec l, ℂ)) (hχ : tsupport χ ⊆ K) (L : ComplexVec d →L[ℂ] ℂ) :
    ∃ T : LinkSobolev A s →L[ℝ] H^{(s : ℝ)}(Vec l),
      ∀ (u : SmoothNormalSection A) (r : ℝ) (x : Vec l), χ x = 1 →
        chartBesselPointEvalL hs (Nat.cast_nonneg s) x
          (T (r⁻¹ • smoothLinkSobolev A hsphere s u)) =
        r⁻¹ • L (euclideanOfReal (u.val (A.param i x)).val) := by
  obtain ⟨T, hT⟩ := exists_chartHeightCoordinateCLM (s := s) hsphere i hK hKi χ hχ L
  refine ⟨T, fun u r x hx => ?_⟩
  obtain ⟨z, hz, hrep⟩ := hT u
  let ev := (chartBesselPointEvalL hs (Nat.cast_nonneg s) x).restrictScalars ℝ
  change ev (T (r⁻¹ • smoothLinkSobolev A hsphere s u)) = _
  rw [T.map_smul, ev.map_smul, hz]
  change r⁻¹ • chartBesselPointEvalL hs (Nat.cast_nonneg s) x
    (SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2 z) = _
  rw [chartBesselPointEvalL_toSchwartz, hrep, hx, one_smul]

/-- On an open plateau, one angular differentiation of the divided height
is a bounded map from link order `s + 1` to chart order `s`. -/
theorem exists_dividedChartHeightDirectionCLM
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) (v : Vec l)
    (hs : (Module.finrank ℝ (Vec l) : ℝ) < 2 * (s : ℝ))
    {K : Set (Vec l)} (hK : IsCompact K) (hKi : K ⊆ (A.param i).source)
    (χ : 𝓢(Vec l, ℂ)) (hχ : tsupport χ ⊆ K) (L : ComplexVec d →L[ℂ] ℂ) :
    ∃ T : LinkSobolev A (s + 1) →L[ℝ] H^{(s : ℝ)}(Vec l),
      ∀ (u : SmoothNormalSection A) (r : ℝ) (x : Vec l), (∀ᶠ y in 𝓝 x, χ y = 1) →
        chartBesselPointEvalL hs (Nat.cast_nonneg s) x
          (T (r⁻¹ • smoothLinkSobolev A hsphere (s + 1) u)) =
        r⁻¹ • (fderiv ℝ (fun y => L (euclideanOfReal (u.val (A.param i y)).val)) x) v := by
  obtain ⟨T, hT⟩ := exists_chartHeightCoordinateCLM (s := s + 1) hsphere i hK hKi χ hχ L
  let D := chartDirectionCLM (show (s : ℝ) + 1 = ((s + 1 : ℕ) : ℝ) by simp) v
  refine ⟨(D.restrictScalars ℝ).comp T, fun u r x hx => ?_⟩
  obtain ⟨z, hz, hrep⟩ := hT u
  have heq : (z : Vec l → ℂ) =ᶠ[𝓝 x] fun y => L (euclideanOfReal (u.val (A.param i y)).val) := by
    filter_upwards [hx] with y hy
    rw [hrep, hy, one_smul]
  let ev := (chartBesselPointEvalL hs (Nat.cast_nonneg s) x).restrictScalars ℝ
  change ev (((D.restrictScalars ℝ).comp T)
    (r⁻¹ • smoothLinkSobolev A hsphere (s + 1) u)) = _
  rw [ContinuousLinearMap.map_smul, ev.map_smul, ContinuousLinearMap.comp_apply, hz]
  change r⁻¹ • chartBesselPointEvalL hs (Nat.cast_nonneg s) x
    (D (SchwartzMap.toBesselPotentialSpaceCLM _ 2 z)) = _
  dsimp only [D]
  rw [chartDirectionCLM_toSchwartz, chartBesselPointEvalL_toSchwartz,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, heq.fderiv_eq]

/-- Localize an angularly constant real coordinate with the fixed chart cutoff. -/
def chartConstantCoordinateCLM (χ : 𝓢(Vec l, ℂ)) : ℝ →L[ℝ] H^{(s : ℝ)}(Vec l) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2 χ)

/-- Evaluating a localized constant gives that coordinate times the cutoff.
In particular it gives the original coordinate wherever the cutoff is one. -/
theorem chartBesselPointEvalL_chartConstantCoordinateCLM
    (hs : (Module.finrank ℝ (Vec l) : ℝ) < 2 * (s : ℝ))
    (χ : 𝓢(Vec l, ℂ)) (b : ℝ) (x : Vec l) :
    chartBesselPointEvalL hs (Nat.cast_nonneg s) x (chartConstantCoordinateCLM (s := s) χ b) =
      b • χ x := by
  let ev := (chartBesselPointEvalL hs (Nat.cast_nonneg s) x).restrictScalars ℝ
  change ev (b • SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2 χ) = _
  calc
    _ = b • ev (SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2 χ) := ev.map_smul b _
    _ = b • χ x := congrArg (b • ·) (chartBesselPointEvalL_toSchwartz hs χ x)

/-- Every bounded angular coordinate of the divided height inherits a
cylinder Hölder bound from the first summand of the weighted mixed norm. -/
theorem cylHolder_dividedHeightCoordinate_le_mixed {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : LinkSobolev A s →L[ℝ] F) (α : ℝ≥0) (R : ℝ)
    (zH : Point n → LinkSobolev A s) (z₀ : Point n → Vec d)
    (z₁ : Point n → ↥(linkDegreeOneSubspace A k))
    (U : Point n → LinkTensorSobolev A 1 s)
    (M : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s))
    (H : Point n → LinkTensorSobolev A 2 s) :
    cylHolder α R (fun p => T (p.1⁻¹ • zH p)) ≤
      (‖T‖₊ : ℝ≥0∞) * cylMinimalXOn A k α 1 (cylinder n R) zH z₀ z₁ U M H := by
  refine (cylHolder_comp_clm_le T (B := ‖T‖₊) le_rfl α R _).trans ?_
  gcongr
  exact (cylMinimalXOn_summands_le A k α R (by rfl :
    cylMinimalXOn A k α 1 (cylinder n R) zH z₀ z₁ U M H ≤
      cylMinimalXOn A k α 1 (cylinder n R) zH z₀ z₁ U M H)).1

end

end Schauder.Analyticity
