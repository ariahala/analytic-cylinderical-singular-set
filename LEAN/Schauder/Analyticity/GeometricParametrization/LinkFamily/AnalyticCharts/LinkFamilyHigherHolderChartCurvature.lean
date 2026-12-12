import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHigherHolderPosition
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHigherHolderGram
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHigherHolderCurvatureOfJets

/-! # The higher Hölder curvature of a normalized graph chart -/

namespace Schauder.Analyticity

open Filter Metric Set TauCeti TopologicalSpace ContinuousLinearMap
open scoped NNReal ContDiff Topology InnerProductSpace Matrix.Norms.Operator

open private matrixEntryL matrixEntryL_apply from Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHigherHolderGram
open private span_range_radialColumns from Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyHolderNormalProjection
open private higherHolderChart_sum_apply from Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHigherHolderCurvatureOfJets

noncomputable section

attribute [local instance] Matrix.linftyOpTopologicalSpace

variable {l d k : ℕ} {α : ℝ≥0} {Ω : Opens (Vec l)}

set_option maxHeartbeats 850000 in
/-- The higher Hölder curvature is analytic at a smooth regular normalized
height. Its evaluations agree locally with the spherical chart two-jet formula. -/
theorem exists_analyticAt_higherHolderChartCurvature
    (hconv : Convex ℝ (Ω : Set (Vec l))) (hα : α ≤ 1) {K U : Set (Vec l)}
    (hΩK : (Ω : Set (Vec l)) ⊆ K) (hKU : K ⊆ U) (hK : IsCompact K)
    (hKconv : Convex ℝ K) (hU : IsOpen U)
    (X₀ W₀ : CkHolderSpaceOn (k + 2) α Ω (Vec d))
    (Y₀ : Vec l → Vec d) (hY₀ : ∀ q : Ω, Y₀ q = X₀ q + W₀ q)
    (hY : ContDiffOn ℝ ((k + 2) + 1 : ℕ) Y₀ U) (hNe : ∀ q ∈ U, Y₀ q ≠ 0)
    (P₀ : CkHolderSpaceOn k α Ω (Vec d →L[ℝ] Vec d))
    (hReg : ∀ q ∈ U,
      let Z := fun x => ‖Y₀ x‖⁻¹ • Y₀ x
      LinearIndependent ℝ (Fin.cons (Z q) (fun a : Fin l => chartPartial a Z q))) :
    ∃ M : CkHolderSpaceOn (k + 2) α Ω (Vec d) → CkHolderSpaceOn k α Ω (Vec d),
      AnalyticAt ℝ M W₀ ∧ ∀ᶠ W in 𝓝 W₀, ∀ (Λ : Set (Vec d)) (f : Vec l → Λ),
        (∀ q : Ω, (f q).val = ‖X₀ q + W q‖⁻¹ • (X₀ q + W q)) →
        ∀ q : Ω, M W q = P₀ q (sphericalChartMeanCurvatureOfJet (sphericalChartTwoJet f q)) ∧
          LinearIndependent ℝ (fun a : Fin l => linkChartVector f a q) := by
  obtain ⟨P, hP, hPos⟩ := exists_analyticAt_normalizedChartPosition hconv hα hΩK hKU hK hKconv hU
    X₀ W₀ Y₀ hY₀ hY hNe
  let Z (x : Vec l) := ‖Y₀ x‖⁻¹ • Y₀ x
  have hZ : ContDiffOn ℝ ((k + 2) + 1 : ℕ) Z U := by
    intro x hx
    have h := hY.contDiffAt (hU.mem_nhds hx)
    exact (((h.norm ℝ (hNe x hx)).inv (norm_ne_zero_iff.mpr (hNe x hx))).smul h).contDiffWithinAt
  have hZrep (q : Ω) : Z q = P W₀ q := by
    rw [hPos.self_of_nhds q, ← hY₀ q]
  let L0 : CkHolderSpaceOn (k + 2) α Ω (Vec d) →L[ℝ] CkHolderSpaceOn k α Ω (Vec d) :=
    (CkHolderSpaceOn.inclusionSuccL (k := k) hconv hα).comp
      (CkHolderSpaceOn.inclusionSuccL (k := k + 1) hconv hα)
  let L1 (a : Fin l) : CkHolderSpaceOn (k + 2) α Ω (Vec d) →L[ℝ] CkHolderSpaceOn k α Ω (Vec d) :=
    (CkHolderSpaceOn.inclusionSuccL (k := k) hconv hα).comp
      (higherHolderChartPartialL (k := k + 1) (α := α) (Ω := Ω) (d := d) a)
  let θ (W : CkHolderSpaceOn (k + 2) α Ω (Vec d)) := L0 (P W)
  let T (W : CkHolderSpaceOn (k + 2) α Ω (Vec d)) (a : Fin l) := L1 a (P W)
  let V (W : CkHolderSpaceOn (k + 2) α Ω (Vec d)) :
      Fin (l + 1) → CkHolderSpaceOn k α Ω (Vec d) := Fin.cons (θ W) (T W)
  let H (W : CkHolderSpaceOn (k + 2) α Ω (Vec d)) (a b : Fin l) :=
    higherHolderChartHessianL a b (P W)
  have hθ (W q) : θ W q = P W q := by
    simp only [θ, L0, ContinuousLinearMap.comp_apply, CkHolderSpaceOn.inclusionSuccL_apply]
  have hT (W a q) {f : Vec l → Vec d} (hf : ∀ p : Ω, f p = P W p) :
      T W a q = chartPartial a f q := by
    simp only [T, L1, ContinuousLinearMap.comp_apply, CkHolderSpaceOn.inclusionSuccL_apply]
    exact higherHolderChartPartialL_apply a (P W) hf q
  have hH (W a b q) {f : Vec l → Vec d} (hf : ∀ p : Ω, f p = P W p) :
      H W a b q = chartPartial a (chartPartial b f) q :=
    higherHolderChartHessianL_apply a b (P W) hf q
  have hTA (a : Fin l) : AnalyticAt ℝ (fun W => T W a) W₀ := ((L1 a).analyticAt _).comp hP
  have hTV : AnalyticAt ℝ T W₀ := AnalyticAt.pi hTA
  have hVA : AnalyticAt ℝ V W₀ := by
    apply AnalyticAt.pi
    intro a
    refine Fin.cases ?_ (fun b => ?_) a
    · change AnalyticAt ℝ (fun W => L0 (P W)) W₀
      exact (L0.analyticAt (P W₀)).comp (f := P) hP
    · simpa only [V, Fin.cons_succ] using hTA b
  let t (q : Vec l) (a : Fin l) := chartPartial a Z q
  let F (q : Vec l) : Fin (l + 1) → Vec d := Fin.cons (Z q) (t q)
  have ht (a : Fin l) : ContDiffOn ℝ (k + 1 : ℕ) (fun q => t q a) U := by
    intro x hx
    have h := hZ.contDiffAt (hU.mem_nhds hx)
    exact ((h.fderiv_right (m := (k + 1 : ℕ)) (by norm_cast; omega)).clm_apply
      contDiffAt_const).contDiffWithinAt
  have hF (a : Fin (l + 1)) : ContDiffOn ℝ (k + 1 : ℕ) (fun q => F q a) U := by
    refine Fin.cases ?_ (fun b => ?_) a
    · simpa only [F, Fin.cons_zero] using hZ.of_le (by exact_mod_cast (show k + 1 ≤ (k + 2) + 1 by omega))
    · simpa only [F, Fin.cons_succ] using ht b
  have htrep (a : Fin l) (q : Ω) : t q a = T W₀ a q := (hT W₀ a q hZrep).symm
  have hFrep (a : Fin (l + 1)) (q : Ω) : F q a = V W₀ a q := by
    refine Fin.cases ?_ (fun b => ?_) a
    · simpa only [F, V, Fin.cons_zero, hθ] using hZrep q
    · simpa only [F, V, Fin.cons_succ] using htrep b q
  have hGt (q : Vec l) (hq : q ∈ U) : (Matrix.gram ℝ (t q)).det ≠ 0 :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.mpr (linearIndependent_finCons.mp (hReg q hq)).1
  have hGv (q : Vec l) (hq : q ∈ U) : (Matrix.gram ℝ (F q)).det ≠ 0 :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.mpr (hReg q hq)
  obtain ⟨It, hIt⟩ := exists_higherHolderChartGramInverse_of_contDiffOn hconv hα hΩK hKU hK hKconv hU
    (T W₀) t htrep ht hGt
  obtain ⟨Iv, hIv⟩ := exists_higherHolderChartGramInverse_of_contDiffOn hconv hα hΩK hKU hK hKconv hU
    (V W₀) F hFrep hF hGv
  let Gt (W : CkHolderSpaceOn (k + 2) α Ω (Vec d)) := higherHolderChartGram hconv hα (T W)
  let Gv (W : CkHolderSpaceOn (k + 2) α Ω (Vec d)) := higherHolderChartGram hconv hα (V W)
  let OneT : CkHolderSpaceOn k α Ω (Matrix (Fin l) (Fin l) ℝ) :=
    contDiffChartHolder Ω hΩK hKU hK hKconv hU hα (fun _ => 1) contDiffOn_const
  let OneV : CkHolderSpaceOn k α Ω (Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ) :=
    contDiffChartHolder Ω hΩK hKU hK hKconv hU hα (fun _ => 1) contDiffOn_const
  have hGt₀ (q : Ω) : (Gt W₀ q).det ≠ 0 := by
    simpa only [Gt, higherHolderChartGram_apply, ← htrep] using hGt q (hKU (hΩK q.property))
  have hGv₀ (q : Ω) : (Gv W₀ q).det ≠ 0 := by
    simpa only [Gv, higherHolderChartGram_apply, ← hFrep] using hGv q (hKU (hΩK q.property))
  obtain ⟨invT, _, hAT, hInvT⟩ := exists_analyticAt_higherHolderMatrixInverse hconv hα OneT
    (fun q => contDiffChartHolder_apply Ω hΩK hKU hK hKconv hU hα _ _ q) (Gt W₀) It hGt₀ hIt
  obtain ⟨invV, _, hAV, hInvV⟩ := exists_analyticAt_higherHolderMatrixInverse hconv hα OneV
    (fun q => contDiffChartHolder_apply Ω hΩK hKU hK hKconv hU hα _ _ q) (Gv W₀) Iv hGv₀ hIv
  have hAGt : AnalyticAt ℝ Gt W₀ := (analyticAt_higherHolderChartGram hconv hα _).comp hTV
  have hAGv : AnalyticAt ℝ Gv W₀ := (analyticAt_higherHolderChartGram hconv hα _).comp hVA
  let idField : CkHolderSpaceOn k α Ω (Vec d →L[ℝ] Vec d) :=
    contDiffChartHolder Ω hΩK hKU hK hKconv hU hα (fun _ => ContinuousLinearMap.id ℝ _) contDiffOn_const
  let Hn (W : CkHolderSpaceOn (k + 2) α Ω (Vec d)) (a b : Fin l) :=
    higherHolderChartNormalPart hconv hα (V W) (invV (Gv W)) (H W a b)
  let entries (W : CkHolderSpaceOn (k + 2) α Ω (Vec d)) (a b : Fin l) :=
    chartHolderCompLeftL (matrixEntryL a b) (invT (Gt W))
  let ev (a : Fin (l + 1)) : (Fin (l + 1) → CkHolderSpaceOn k α Ω (Vec d)) →L[ℝ]
      CkHolderSpaceOn k α Ω (Vec d) := ContinuousLinearMap.proj a
  have hVAi (a : Fin (l + 1)) : AnalyticAt ℝ (fun W => V W a) W₀ := ((ev a).analyticAt _).comp hVA
  have hAHn (a b : Fin l) : AnalyticAt ℝ (fun W => Hn W a b) W₀ :=
    analyticAt_higherHolderChartNormalPart hconv hα V (fun W => invV (Gv W)) (fun W => H W a b)
      hVAi (hAV.comp hAGv) ((ContinuousLinearMap.analyticAt (higherHolderChartHessianL a b) _).comp hP)
  have hAentries (a b : Fin l) : AnalyticAt ℝ (fun W => entries W a b) W₀ :=
    ((chartHolderCompLeftL (matrixEntryL a b)).analyticAt _).comp (hAT.comp hAGt)
  refine ⟨fun W => projectedChartHigherHolderCurvatureOfCoefficients hconv hα P₀
    (entries W) idField (Hn W),
    analyticAt_projectedChartHigherHolderCurvatureOfCoefficients
      hconv hα P₀ entries (fun _ => idField) Hn hAentries analyticAt_const hAHn, ?_⟩
  filter_upwards [hPos, hAGt.continuousAt.tendsto.eventually hInvT,
    hAGv.continuousAt.tendsto.eventually hInvV] with W hPval hTr hVr
  intro Λ f hf q
  have hrep (p : Ω) : (f p).val = P W p := (hf p).trans (hPval p).symm
  have hTrep (a : Fin l) : T W a q = linkChartVector f a q := hT W a q hrep
  have hθrep : θ W q = (f q).val := (hθ W q).trans (hrep q).symm
  constructor
  · have hframe : (fun a => V W a q) = Fin.cons (θ W q) (fun a => T W a q) := by
      funext a
      exact Fin.cases rfl (fun _ => rfl) a
    rw [hθrep] at hframe
    have hspan : Submodule.span ℝ (Set.range (fun a => V W a q)) =
        (sphericalChartRadialDifferential l d ((f q).val, fderiv ℝ (fun x => (f x).val) q)).range := by
      rw [hframe, show (fun a => T W a q) =
        (fun a => (fderiv ℝ (fun x => (f x).val) q) (EuclideanSpace.single a 1)) from funext hTrep]
      exact span_range_radialColumns ((f q).val) (fderiv ℝ (fun x => (f x).val) q)
    have he (a b : Fin l) : entries W a b q =
        (Matrix.gram ℝ (fun j => linkChartVector f j q))⁻¹ a b := by
      simp only [entries, chartHolderCompLeftL_apply, matrixEntryL_apply, (hTr q).1, Gt,
        higherHolderChartGram_apply, hTrep]
    have hn (a b : Fin l) : Hn W a b q =
        (sphericalChartRadialDifferential l d ((f q).val, fderiv ℝ (fun x => (f x).val) q)).rangeᗮ.starProjection
          (chartPartial a (linkChartVector f b) q) := by
      change higherHolderChartNormalPart hconv hα (V W) (invV (Gv W)) (H W a b) q = _
      rw [higherHolderChartNormalPart_apply hconv hα (V W) (invV (Gv W)) (H W a b) q
        (by simpa only [Gv, higherHolderChartGram_apply] using (hVr q).1)
        (by simpa only [Gv, higherHolderChartGram_apply] using (hVr q).2), hspan, hH W a b q (f := fun p => (f p).val) hrep]
      rfl
    have hid : idField q = ContinuousLinearMap.id ℝ (Vec d) :=
      contDiffChartHolder_apply Ω hΩK hKU hK hKconv hU hα _ _ q
    simp only [projectedChartHigherHolderCurvatureOfCoefficients, holderChartBilinearL_apply,
      ContinuousLinearMap.id_apply, higherHolderChart_sum_apply, ContinuousLinearMap.lsmul_apply,
      sphericalChartMeanCurvatureOfJet, sphericalChartTwoJet, he, hn, hid, linkChartVector, chartPartial]
  · apply Matrix.det_gram_ne_zero_iff_linearIndependent.mp
    simpa only [Gt, higherHolderChartGram_apply, hTrep] using (hTr q).2

end

end Schauder.Analyticity
