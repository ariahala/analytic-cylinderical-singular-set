import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationFrameHessian
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationChartBasis
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationTest
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonSliceEuclideanModelDensity
import Schauder.Geometry.Link.Spectral.LinkTranslationIsolatedVertex
import Schauder.Geometry.Link.Jacobi.LinkTranslationChartGeometry

/-! # The translation block of the model area Hessian -/

namespace Schauder.Analyticity

open Set MeasureTheory Matrix Filter
open scoped InnerProductSpace

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)}

/-- The translation metric of the link, expressed as the adjoint square of the
order-zero translation realization. -/
def simonTranslationGramOperator (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) : Vec d →L[ℝ] Vec d :=
  let I := (linkTranslationJetLinear A hsphere).toContinuousLinearMap
  I.adjoint.comp I

/-- The angular pairing of two normal translations is the translation metric. -/
theorem simonTranslationGramOperator_inner (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (a b : Vec d) :
    ⟪simonTranslationGramOperator A hsphere a, b⟫_ℝ =
      ∫ θ, ⟪(sphericalNormalFiber Γ θ).starProjection a,
        (sphericalNormalFiber Γ θ).starProjection b⟫_ℝ ∂A.riemannianVolume := by
  let I := (linkTranslationJetLinear A hsphere).toContinuousLinearMap
  change ⟪I.adjoint (I a), b⟫_ℝ = _
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact inner_smoothLinkJet_zero A (linkTranslationSection A hsphere a)
    (linkTranslationSection A hsphere b) (I a) (I b)
    (ae_smoothLinkSobolev A hsphere (linkTranslationSection A hsphere a))
    (ae_smoothLinkSobolev A hsphere (linkTranslationSection A hsphere b))

/-- The isolated vertex condition rules out translation vectors of zero length
in the angular metric. -/
theorem simonTranslationGramOperator_pos (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hl : 0 < l) (h : is_minimal_cone_link A)
    {w : Vec d} (hw : w ≠ 0) :
    0 < ⟪simonTranslationGramOperator A hsphere w, w⟫_ℝ := by
  let I := (linkTranslationJetLinear A hsphere).toContinuousLinearMap
  change 0 < ⟪I.adjoint (I w), w⟫_ℝ
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_pos]
  exact fun he => hw (linkTranslationJetLinear_injective_of_minimalConeLink A hl h hsphere
    (he.trans (map_zero I).symm))

/-- Divergence of the model translation currents, with the link metric
retained, is the metric applied to the scaled translation operator. -/
theorem simonTranslationGramOperator_scaled_divergence
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (u : Point n → Vec d) (p : Point n) (hp : p.1 ≠ 0)
    (hu : ∀ j, DifferentiableAt ℝ (dirDeriv (coordDir n j) u) p) :
    let G := simonTranslationGramOperator A hsphere
    ((k : ℝ) - 1) • G (dirDeriv (radialDir n) u p) +
        p.1 • ∑ j, dirDeriv (coordDir n j) (fun z => G (dirDeriv (coordDir n j) u z)) p =
      G (p.1 • translationOp k u p) := by
  intro G
  have hd (j : Fin (n+1)) :
      dirDeriv (coordDir n j) (fun z => G (dirDeriv (coordDir n j) u z)) p =
        G (dirDeriv (coordDir n j) (dirDeriv (coordDir n j) u) p) :=
    congrArg (fun L : Point n →L[ℝ] Vec d => L (coordDir n j))
      ((G.hasFDerivAt.comp p (hu j).hasFDerivAt).fderiv)
  simp_rw [hd]
  simp only [Fin.sum_univ_succ, coordDir, Fin.cases_zero, Fin.cases_succ,
    translationOp, map_add, map_smul, map_sum, smul_add, smul_smul]
  rw [mul_div_cancel₀ _ hp]
  abel


private theorem simonModelTranslationDensity_sq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (v : E → NormalSection Γ) (hv : v 0 = 0) (hk : k = l+1)
    (i : Fin A.count) (x : Vec l) (a : Point n →L[ℝ] Vec d) :
    let θ := (A.param i x).val
    let D := fderiv ℝ (fun y => (A.param i y).val) x
    let S := (splitCoords d n).symm
    simonSliceEuclideanJetDensity A v hk i x 0 a 0 0 0 0 ^ 2 =
      (gram ℝ (Sum.elim
        (fun j => S (a (coordDir n j) + (coordDir n j).1 • θ, (coordDir n j).2))
        (fun c : Fin l => S (D (EuclideanSpace.single c 1), 0)))).det := by
  intro θ D S
  let T := simonEuclideanChartCoords n hk
  let r := ContinuousLinearMap.fst ℝ ℝ (Vec n)
  let base := ContinuousLinearMap.fst ℝ (Point n) (Vec l)
  let angular := ContinuousLinearMap.snd ℝ (Point n) (Vec l)
  let axial := ContinuousLinearMap.snd ℝ ℝ (Vec n)
  let L := S.toContinuousLinearMap.comp
    ((((a + r.smulRight θ).comp base + D.comp angular).prod (axial.comp base)).comp
      T.toContinuousLinearMap)
  have hL (u : Vec (k+n)) :
      L u = S (a (T u).1 + (T u).1.1 • θ + D (T u).2, (T u).1.2) := rfl
  have hΘ (y : Vec l) : linkDirection (v 0) (A.param i y) = (A.param i y).val := by
    simp [hv, linkDirection, hsphere (A.param i y)]
  have hframe : simonSliceEuclideanJetFrame A v hk i x 0 a 0 0 0 0 =
      fun j => L (EuclideanSpace.single j 1) := by
    funext j
    simp only [hL, simonSliceEuclideanJetFrame, simonSliceBaseTangent, simonSliceAngularTangent,
      hΘ, zero_apply, map_zero, add_zero, Prod.mk_add_mk, T, S, θ, D]
  change Real.sqrt (gram ℝ _).det ^ 2 = _
  rw [hframe]
  change regularChartJacobian L ^ 2 = _
  rw [regularChartJacobian_sq_eq_simonBaseAngularGram hk L]
  congr 2
  funext j
  cases j <;> simp [hL,T]

/-- Independent radial and axial translation columns of the literal Simon area
density. Its chart-relative second derivative is the sum of the squared
spherical normal projections of those columns. -/
theorem hasDerivAt_deriv_simonModelTranslationDensity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (v : E → NormalSection Γ) (hv : v 0 = 0) (hk : k = l+1)
    (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source)
    (a : Point n →L[ℝ] Vec d) :
    HasDerivAt (deriv (fun s : ℝ =>
      simonSliceEuclideanJetDensity A v hk i x 0 (s • a) 0 0 0 0 /
        Real.sqrt (linkChartMetric (A.param i) x).det))
      (∑ j, ‖(sphericalNormalFiber Γ (A.param i x)).starProjection (a (coordDir n j))‖ ^ 2) 0 := by
  classical
  let θ := (A.param i x).val
  let D := fderiv ℝ (fun y => (A.param i y).val) x
  let S := (splitCoords d n).symm
  let ang (c : Fin l) := S (D (EuclideanSpace.single c 1), 0)
  let F (j : Fin (n+1)) := S ((coordDir n j).1 • θ, (coordDir n j).2)
  let w (j : Fin (n+1)) := a (coordDir n j)
  let N := sphericalNormalFiber Γ (A.param i x)
  let z (j : Fin (n+1)) := N.starProjection (w j)
  let K := (ℝ ∙ θ) ⊔ D.toLinearMap.range
  have hN : N = Kᗮ := by
    change sphericalNormalFiber Γ (A.param i x) = _
    rw [sphericalNormalFiber_eq_orthogonal_radial_tangent,
      A.linkTangentFiber_eq_range_chartDerivative hx]
  have hz (j : Fin (n+1)) : z j ∈ Kᗮ := hN ▸ (N.orthogonalProjectionOnto (w j)).property
  have hθK : θ ∈ K := Submodule.mem_sup_left (Submodule.mem_span_singleton_self θ)
  have hDK (u : Vec l) : D u ∈ K := Submodule.mem_sup_right ⟨u,rfl⟩
  have hθz (j : Fin (n+1)) : ⟪θ,z j⟫_ℝ = 0 := (K.mem_orthogonal _).mp (hz j) _ hθK
  have hDz (u : Vec l) (j : Fin (n+1)) : ⟪D u,z j⟫_ℝ = 0 :=
    (K.mem_orthogonal _).mp (hz j) _ (hDK u)
  have hθD (u : Vec l) : ⟪θ,D u⟫_ℝ = 0 := A.inner_chartDerivative_radial_eq_zero hsphere hx u
  have hθθ : ⟪θ,θ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hsphere _, one_pow]
  let c (j : Fin (n+1)) := ⟪θ, w j⟫_ℝ
  let coeff (j : Fin (n+1)) (q : Fin l) := linkTangentCoeff (A.param i) x (w j) q
  have hw (j : Fin (n+1)) : w j = z j + c j • θ +
      ∑ q : Fin l, coeff j q • D (EuclideanSpace.single q 1) :=
    A.ambient_eq_normal_add_radial_add_tangent hsphere hx (w j)
  let H (j : Fin (n+1)) := S (z j + c j • θ, 0)
  have hg : gram ℝ F = 1 := by
    ext j m
    simp only [gram_apply,F,S,inner_splitCoords_symm,real_inner_smul_left,real_inner_smul_right,hθθ,Matrix.one_apply]
    induction j using Fin.cases <;> induction m using Fin.cases <;>
      simp [coordDir,radialDir,tangentDir,
        EuclideanSpace.inner_single_left,PiLp.single_apply,eq_comm]
  have hrow (j m : Fin (n+1)) (hj : j ≠ 0) : ⟪F j,H m⟫_ℝ = 0 := by
    induction j using Fin.cases
    · exact (hj rfl).elim
    · simp [F,H,S,coordDir,tangentDir]
  have horth (t : ℝ) (j : Fin (n+1)) (q : Fin l) : ⟪F j + t • H j,ang q⟫_ℝ = 0 := by
    have hzd : ∀ u, ⟪z j,D u⟫_ℝ = 0 := fun u => (real_inner_comm _ _).trans (hDz u j)
    simp only [F,H,ang,S,inner_add_left,real_inner_smul_left,inner_splitCoords_symm,inner_zero_right,
      add_zero,hθD,hzd,mul_zero]
  have hang : gram ℝ ang = linkChartMetric (A.param i) x := by
    ext b c
    simp only [gram_apply, ang, S, inner_splitCoords_symm, inner_zero_left, add_zero]
    rfl
  let m := Real.sqrt (linkChartMetric (A.param i) x).det
  have hm : 0 < m := Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos
  let density (s : ℝ) := simonSliceEuclideanJetDensity A v hk i x 0 (s • a) 0 0 0 0
  have hpath (s : ℝ) : density s / m = Real.sqrt (gram ℝ (fun j => F j + s • H j)).det := by
    let C : Matrix (Fin (n+1)) (Fin l) ℝ := fun j q => s * coeff j q
    have heq (j : Fin (n+1)) :
        S ((s • a) (coordDir n j) + (coordDir n j).1 • θ, (coordDir n j).2) =
          F j + s • H j + ∑ q, C j q • ang q := by
      apply S.symm.injective
      simp only [map_add,map_sum,map_smul,F,H,ang,S.symm_apply_apply,Prod.smul_mk,smul_zero,
        Prod.mk_add_mk,add_zero,smul_apply]
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.fst_sum]
        change s • w j + _ = _ + ∑ q, C j q • D (EuclideanSpace.single q 1)
        rw [hw j,smul_add,Finset.smul_sum]
        simp only [C, smul_smul]
        abel
      · simp [Prod.snd_sum]
    have hsq := simonModelTranslationDensity_sq A hsphere v hv hk i x (s • a)
    change density s ^ 2 =
      (gram ℝ (Sum.elim (fun j => S ((s • a) (coordDir n j) + (coordDir n j).1 • θ, _)) ang)).det at hsq
    simp_rw [heq] at hsq
    rw [det_gram_base_add_angular _ _ C (horth s), hang] at hsq
    apply (div_eq_iff hm.ne').mpr
    have hpos := (posSemidef_gram ℝ (fun j => F j + s • H j)).det_nonneg
    have hsnon : 0 ≤ density s := Real.sqrt_nonneg _
    have hs := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq hsnon, Real.sqrt_mul hpos] at hs
  have hval (j : Fin (n+1)) : ‖H j‖^2 - ⟪F 0,H j⟫_ℝ^2 = ‖z j‖^2 := by
    rw [show ‖H j‖^2 = ‖z j + c j • θ‖^2 + ‖(0 : Vec n)‖^2 from norm_sq_splitCoords_symm _]
    have hzθ : ⟪z j, θ⟫_ℝ = 0 := (real_inner_comm _ _).trans (hθz j)
    have hunit : ‖θ‖ = 1 := hsphere _
    simp only [F,H,S,coordDir,Fin.cases_zero,radialDir,one_smul,inner_splitCoords_symm,
      inner_zero_left,add_zero,inner_add_right,real_inner_smul_right,hθz,hθθ,mul_one,zero_add,
      norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow, norm_add_sq_real,
      norm_smul,Real.norm_eq_abs,sq_abs,hunit,
      hzθ, mul_zero]
    ring
  change HasDerivAt (deriv (fun s => density s / m)) (∑ j, ‖z j‖^2) 0
  simp_rw [hpath]
  simpa only [hval] using hasDerivAt_deriv_baseFrameArea_of_radialRow F H hg 0 hrow


/-- The model relative area density as a function of the independent
translation jet at one link coordinate. -/
def simonModelTranslationDensity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : LinkAtlas l Γ) (v : E → NormalSection Γ) (hk : k = l+1)
    (i : Fin A.count) (x : Vec l) (a : Point n →L[ℝ] Vec d) : ℝ :=
  simonSliceEuclideanJetDensity A v hk i x 0 a 0 0 0 0 /
    Real.sqrt (linkChartMetric (A.param i) x).det

private theorem analyticAt_simonModelTranslationDensity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (v : E → NormalSection Γ) (hv : v 0 = 0) (hk : k = l+1)
    (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source) :
    AnalyticAt ℝ (simonModelTranslationDensity (n := n) A v hk i x) 0 := by
  change AnalyticAt ℝ (fun a : Point n →L[ℝ] Vec d =>
    simonSliceEuclideanJetDensity A v hk i x 0 a 0 0 0 0 /
      Real.sqrt (linkChartMetric (A.param i) x).det) 0
  apply AnalyticAt.div_const
  apply analyticAt_sqrt_gram_det (v := fun j a => simonSliceEuclideanJetFrame A v hk i x 0 a 0 0 0 0 j)
  · intro j
    let u := simonEuclideanChartCoords n hk (EuclideanSpace.single j 1)
    let S := (splitCoords d n).symm
    let q := u.1.1 • linkDirection (v 0) (A.param i x)
    let f := fun z => linkDirection (v 0) (A.param i z)
    let cq := fderiv ℝ f x u.2
    have ha := (ContinuousLinearMap.apply ℝ (Vec d) u.1).analyticAt (0 : Point n →L[ℝ] Vec d)
    have hpair : AnalyticAt ℝ (fun a : Point n →L[ℝ] Vec d => (a u.1 + q + cq, u.1.2)) 0 :=
      ((ha.add analyticAt_const).add analyticAt_const).prod analyticAt_const
    convert (S.toContinuousLinearMap.analyticAt _).comp hpair using 1
    funext a
    simp only [simonSliceEuclideanJetFrame,simonSliceBaseTangent,simonSliceAngularTangent,
      zero_apply,map_zero,add_zero,Prod.mk_add_mk, S, u, q, cq, f]
    rfl
  · exact det_gram_simonSliceEuclideanJetFrame_zero_pos hsphere v hv n hk i hx

private theorem second_lineDeriv_eq_fderiv_fderiv {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (F : Z → ℝ) (hF : ContDiffAt ℝ 2 F 0) (a : Z) :
    deriv (deriv (fun s : ℝ => F (s • a))) 0 = fderiv ℝ (fderiv ℝ F) 0 a a := by
  let ev := ContinuousLinearMap.apply ℝ ℝ a
  have ht (s : ℝ) : HasDerivAt (fun t : ℝ => t • a) a s := by
    simpa only [id_eq,one_smul] using (hasDerivAt_id s).smul_const a
  have hd := ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h := hd.comp_hasDerivAt_of_eq 0 (ht 0) (zero_smul ℝ a).symm
  have he := ev.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  apply (he.congr_of_eventuallyEq _).deriv
  have hnear := (hF.eventually (by norm_num)).mono fun _ hz => hz.differentiableAt (by norm_num)
  have hcont : Filter.Tendsto (fun t : ℝ => t • a) (nhds 0) (nhds (0 : Z)) := by
    simpa using (ht 0).continuousAt.tendsto
  filter_upwards [hcont hnear] with t hdiff
  exact (hdiff.hasFDerivAt.comp_hasDerivAt t (ht t)).deriv

/-- The mixed Fréchet Hessian in two independent translation jets, in an
arbitrary regular link chart. -/
theorem fderiv_fderiv_simonModelTranslationDensity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (v : E → NormalSection Γ) (hv : v 0 = 0) (hk : k = l+1)
    (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source)
    (a b : Point n →L[ℝ] Vec d) :
    fderiv ℝ (fderiv ℝ (simonModelTranslationDensity A v hk i x)) 0 a b =
      ∑ j, ⟪(sphericalNormalFiber Γ (A.param i x)).starProjection (a (coordDir n j)),
        (sphericalNormalFiber Γ (A.param i x)).starProjection (b (coordDir n j))⟫_ℝ := by
  let F := simonModelTranslationDensity (n := n) A v hk i x
  let H := fderiv ℝ (fderiv ℝ F) 0
  let Q := (sphericalNormalFiber Γ (A.param i x)).starProjection
  have hC : ContDiffAt ℝ 2 F 0 := (analyticAt_simonModelTranslationDensity A hsphere v hv hk i hx).contDiffAt
  have hd (c : Point n →L[ℝ] Vec d) : H c c = ∑ j, ‖Q (c (coordDir n j))‖^2 :=
    (second_lineDeriv_eq_fderiv_fderiv F hC c).symm.trans
      (hasDerivAt_deriv_simonModelTranslationDensity A hsphere v hv hk i hx c).deriv
  have hp := hd (a+b)
  have hsym : H b a = H a b := hC.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) b a
  simp only [map_add, add_apply, norm_add_sq_real, Finset.sum_add_distrib,
    ← Finset.mul_sum, hd, hsym] at hp
  change H a b = _
  linarith


open private LinkAtlas.isFiniteMeasure_riemannianVolume
  from Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

/-- Integrating the mixed Hessian of the relative area density gives the
translation metric in every radial and axial slot. Each link point is
evaluated in a chart containing it. -/
theorem integral_fderiv_fderiv_simonModelTranslationDensity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (v : E → NormalSection Γ) (hv : v 0 = 0) (hk : k = l+1)
    (a b : Point n →L[ℝ] Vec d) :
    (∫ θ : Γ, let i := (A.covers θ).choose
              let x := (A.param i).symm θ
              fderiv ℝ (fderiv ℝ (simonModelTranslationDensity A v hk i x)) 0 a b
        ∂A.riemannianVolume) =
      ∑ j, ⟪simonTranslationGramOperator A hsphere (a (coordDir n j)), b (coordDir n j)⟫_ℝ := by
  let pair (j : Fin (n+1)) (θ : Γ) :=
    ⟪(sphericalNormalFiber Γ θ).starProjection (a (coordDir n j)),
      (sphericalNormalFiber Γ θ).starProjection (b (coordDir n j))⟫_ℝ
  have heq (θ : Γ) :
      let i := (A.covers θ).choose
      let x := (A.param i).symm θ
      fderiv ℝ (fderiv ℝ (simonModelTranslationDensity A v hk i x)) 0 a b = ∑ j, pair j θ := by
    intro i x
    have ht : θ ∈ (A.param i).target := (A.covers θ).choose_spec
    rw [fderiv_fderiv_simonModelTranslationDensity A hsphere v hv hk i ((A.param i).map_target ht),
      show (A.param i) x = θ from (A.param i).right_inv ht]
  let _ := A.chartedSpace
  let : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let : IsFiniteMeasure A.riemannianVolume := LinkAtlas.isFiniteMeasure_riemannianVolume A
  have hcont (w : Vec d) : Continuous (fun θ : Γ => (sphericalNormalFiber Γ θ).starProjection w) :=
    (SmoothNormalSection.contMDiff_ambient A (linkTranslationSection A hsphere w)).continuous
  have hInt (j : Fin (n+1)) : Integrable (pair j) A.riemannianVolume :=
    ((hcont _).inner (hcont _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [heq]
  rw [integral_finsetSum _ fun j _ => hInt j]
  exact Finset.sum_congr rfl fun j _ => (simonTranslationGramOperator_inner A hsphere _ _).symm


/-- The linearized translation current paired with a test vector in the
independent radial or axial slot. -/
def simonModelTranslationCurrent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : LinkAtlas l Γ) (v : E → NormalSection Γ) (hk : k = l+1)
    (a : Point n →L[ℝ] Vec d) (j : Fin (n+1)) (w : Vec d) : ℝ :=
  ∫ θ : Γ, let i := (A.covers θ).choose
           let x := (A.param i).symm θ
           fderiv ℝ (fderiv ℝ (simonModelTranslationDensity A v hk i x)) 0 a
             ((simonBaseCoordinate n j).smulRight w)
    ∂A.riemannianVolume

/-- The angular integral of the literal density Hessian in one independent
translation column evaluates the translation metric on that column. -/
theorem simonModelTranslationCurrent_eq_inner {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (v : E → NormalSection Γ) (hv : v 0 = 0) (hk : k = l+1)
    (a : Point n →L[ℝ] Vec d) (j : Fin (n+1)) (w : Vec d) :
    simonModelTranslationCurrent A v hk a j w =
      ⟪simonTranslationGramOperator A hsphere (a (coordDir n j)), w⟫_ℝ := by
  have hc (m : Fin (n+1)) : simonBaseCoordinate n j (coordDir n m) = if j = m then 1 else 0 := by
    induction j using Fin.cases <;> induction m using Fin.cases <;>
      simp [simonBaseCoordinate,coordDir,radialDir,tangentDir,PiLp.single_apply,eq_comm]
  rw [simonModelTranslationCurrent,
    integral_fderiv_fderiv_simonModelTranslationDensity A hsphere v hv hk]
  simp only [ContinuousLinearMap.smulRight_apply,hc,real_inner_smul_right]
  simp [ite_mul]

/-- Differentiating the angularly integrated model currents and combining
their divergence with the radial weight produces the translation operator,
paired through the same positive Gram matrix. -/
theorem scaled_simonModelTranslationCurrent_eq_translationOp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (v : E → NormalSection Γ) (hv : v 0 = 0) (hk : k = l+1)
    (u : Point n → Vec d) (p : Point n) (hp : p.1 ≠ 0)
    (hu : ∀ j, DifferentiableAt ℝ (dirDeriv (coordDir n j) u) p) (w : Vec d) :
    ((k : ℝ)-1) * simonModelTranslationCurrent A v hk (fderiv ℝ u p) 0 w +
        p.1 * ∑ j, dirDeriv (coordDir n j)
          (fun z => simonModelTranslationCurrent A v hk (fderiv ℝ u z) j w) p =
      ⟪simonTranslationGramOperator A hsphere (p.1 • translationOp k u p), w⟫_ℝ := by
  let G := simonTranslationGramOperator A hsphere
  let e := innerSL ℝ w
  have hpair (x : Vec d) : e x = ⟪x,w⟫_ℝ := by
    change ⟪w,x⟫_ℝ = ⟪x,w⟫_ℝ
    exact real_inner_comm x w
  have hcur (z : Point n) (j : Fin (n+1)) :
      simonModelTranslationCurrent A v hk (fderiv ℝ u z) j w = e (G (dirDeriv (coordDir n j) u z)) :=
    (simonModelTranslationCurrent_eq_inner A hsphere v hv hk _ j w).trans (hpair _).symm
  have hdir (j : Fin (n+1)) :
      dirDeriv (coordDir n j) (fun z => e (G (dirDeriv (coordDir n j) u z))) p =
        e (dirDeriv (coordDir n j) (fun z => G (dirDeriv (coordDir n j) u z)) p) :=
    congrArg (fun L : Point n →L[ℝ] ℝ => L (coordDir n j))
      ((e.hasFDerivAt.comp p (G.differentiableAt.comp p (hu j)).hasFDerivAt).fderiv)
  simp_rw [hcur, hdir, ← hpair]
  have h := congrArg e (simonTranslationGramOperator_scaled_divergence (k := k) A hsphere u p hp hu)
  simpa only [G, coordDir, Fin.cases_zero, map_add,map_smul,map_sum,smul_eq_mul] using h

/-- The vector characterized by the Gram-normalized translation currents is
uniquely the radial scale times the translation Jacobi operator. -/
theorem simonModelTranslationCurrent_normalized_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hl : 0 < l) (hcone : is_minimal_cone_link A)
    (v : E → NormalSection Γ) (hv : v 0 = 0) (hk : k = l+1)
    (u : Point n → Vec d) (p : Point n) (hp : p.1 ≠ 0)
    (hu : ∀ j, DifferentiableAt ℝ (dirDeriv (coordDir n j) u) p) (z : Vec d) :
    (∀ w, ⟪simonTranslationGramOperator A hsphere z,w⟫_ℝ =
        ((k : ℝ)-1) * simonModelTranslationCurrent A v hk (fderiv ℝ u p) 0 w +
          p.1 * ∑ j, dirDeriv (coordDir n j)
            (fun t => simonModelTranslationCurrent A v hk (fderiv ℝ u t) j w) p) ↔
      z = p.1 • translationOp k u p := by
  simp_rw [scaled_simonModelTranslationCurrent_eq_translationOp A hsphere v hv hk u p hp hu]
  constructor
  · intro h
    by_contra hne
    let b := p.1 • translationOp k u p
    have hpos := simonTranslationGramOperator_pos A hsphere hl hcone (sub_ne_zero.mpr hne)
    rw [map_sub,inner_sub_left,h (z-b),sub_self] at hpos
    exact lt_irrefl _ hpos
  · rintro rfl w
    rfl

end
end Schauder.Analyticity
