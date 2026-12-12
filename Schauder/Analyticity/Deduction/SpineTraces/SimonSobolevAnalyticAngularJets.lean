import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkAngularC2Sobolev
import Schauder.Analyticity.Deduction.TangentCylinderRecovery.SimonTiltedLabelAnalytic
import Schauder.Geometry.Link.Spectral.LinkExceptionalLocalRellich

/-! # Analytic uniform angular jets of a Sobolev-valued spine trace -/

namespace Schauder.Analyticity

open Set Metric
open scoped BoundedContinuousFunction ContDiff ENNReal

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

private def combineNormalSections (a b : ℝ) (u v : SmoothNormalSection A) : SmoothNormalSection A :=
  ⟨fun θ => a • u.val θ + b • v.val θ, fun i m =>
    ((u.property i m).const_smul a).add ((v.property i m).const_smul b)⟩

private theorem exists_sobolev_extension {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (m : ℕ)
    (f : SmoothNormalSection A → F) {B : ℝ}
    (hbound : ∀ u, ‖f u‖ ≤ B * ‖smoothLinkSobolev A hsphere m u‖)
    (hlinear : ∀ a b u v, f (combineNormalSections a b u v) = a • f u + b • f v) :
    ∃ T : LinkSobolev A m →L[ℝ] F, ∀ u, T (smoothLinkSobolev A hsphere m u) = f u := by
  classical
  let D := Submodule.span ℝ (smoothLinkJets A m)
  let j : D →ₗ[ℝ] LinkSobolev A m := D.subtype.codRestrict _
    fun x => Submodule.le_topologicalClosure D x.property
  let J := smoothLinkSobolev A hsphere m
  have hJ (u : SmoothNormalSection A) : (J u).val ∈ D :=
    Submodule.subset_span ⟨u, ae_smoothLinkSobolev A hsphere u⟩
  have hdense : DenseRange j := (denseRange_smoothLinkSobolev A hsphere m).mono (by
    rintro _ ⟨u, rfl⟩
    exact ⟨⟨(J u).val, hJ u⟩, rfl⟩)
  have hrepr (x : D) : ∃ u, J u = j x := by
    have hx : x.val ∈ smoothLinkJets A m := by
      rw [← span_smoothLinkJets_eq A hsphere m]
      exact x.property
    obtain ⟨u, hu⟩ := hx
    exact ⟨u, Subtype.ext (smoothLinkSobolev_eq_of_ae A hsphere u hu)⟩
  choose u hu using hrepr
  have hJlinear a b (v w : SmoothNormalSection A) :
      J (combineNormalSections a b v w) = a • J v + b • J w :=
    smoothLinkSobolev_linear_combination A hsphere m v w _ a b fun _ => rfl
  have hcongr {v w : SmoothNormalSection A} (h : J v = J w) : f v = f w := by
    have hz : J (combineNormalSections 1 (-1) v w) = 0 := by
      rw [hJlinear, h]
      simp
    have hb := hbound (combineNormalSections 1 (-1) v w)
    change ‖f (combineNormalSections 1 (-1) v w)‖ ≤ B * ‖J (combineNormalSections 1 (-1) v w)‖ at hb
    rw [hz, hlinear, norm_zero, mul_zero] at hb
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [one_smul, neg_smul, sub_eq_add_neg] using hb))
  let P : D →ₗ[ℝ] F :=
    { toFun := fun x => f (u x)
      map_add' := by
        intro x y
        rw [← one_smul ℝ (f (u x)), ← one_smul ℝ (f (u y)), ← hlinear]
        apply hcongr
        rw [hu, hJlinear, hu, hu, map_add, one_smul, one_smul]
      map_smul' := by
        intro a x
        change f (u (a • x)) = a • f (u x)
        have he := hlinear a 0 (u x) (u x)
        rw [zero_smul, add_zero] at he
        rw [← he]
        apply hcongr
        rw [hu, hJlinear, hu, map_smul, zero_smul, add_zero] }
  have hP (x : D) : ‖P x‖ ≤ B * ‖j x‖ := by
    change ‖f (u x)‖ ≤ B * ‖j x‖
    rw [← hu]
    exact hbound _
  refine ⟨P.extendOfNorm j, fun v => ?_⟩
  let x : D := ⟨(J v).val, hJ v⟩
  change P.extendOfNorm j (j x) = f v
  rw [LinearMap.extendOfNorm_eq hdense ⟨B,hP⟩]
  exact hcongr (hu x)

private def smoothSectionChartJet (i : Fin A.count) (direction : Option (Fin l))
    (u : SmoothNormalSection A) : Vec l → Vec d :=
  match direction with
  | none => fun p => (u.val (A.param i p)).val
  | some a => chartPartial a (fun p => (u.val (A.param i p)).val)

private theorem smoothSectionChartJet_continuousOn (i : Fin A.count) (direction : Option (Fin l))
    (u : SmoothNormalSection A) : ContinuousOn (smoothSectionChartJet i direction u) (A.param i).source := by
  cases direction with
  | none => exact (u.property i 0).continuousOn
  | some a =>
    have hd : ContDiffOn ℝ 1 (fun p => (u.val (A.param i p)).val) (A.param i).source :=
      u.property i 1
    have hf := hd.continuousOn_fderiv_of_isOpen (A.param i).open_source (by norm_num)
    exact hf.clm_apply continuousOn_const

private theorem smoothSectionChartJet_linear (i : Fin A.count) (direction : Option (Fin l))
    {p : Vec l} (hp : p ∈ (A.param i).source) (a b : ℝ) (u v : SmoothNormalSection A) :
    smoothSectionChartJet i direction (combineNormalSections a b u v) p =
    a • smoothSectionChartJet i direction u p + b • smoothSectionChartJet i direction v p := by
  cases direction with
  | none => rfl
  | some e =>
    let f (z : Vec l) := (u.val (A.param i z)).val
    let g (z : Vec l) := (v.val (A.param i z)).val
    have hf : DifferentiableAt ℝ f p :=
      ((u.property i 1).contDiffAt ((A.param i).open_source.mem_nhds hp)).differentiableAt (by norm_num)
    have hg : DifferentiableAt ℝ g p :=
      ((v.property i 1).contDiffAt ((A.param i).open_source.mem_nhds hp)).differentiableAt (by norm_num)
    let bvec : Vec l := EuclideanSpace.single e 1
    change (fderiv ℝ (a • f + b • g) p) bvec =
      a • (fderiv ℝ f p) bvec + b • (fderiv ℝ g p) bvec
    rw [fderiv_add (hf.const_smul a) (hg.const_smul b),
      fderiv_const_smul hf a, fderiv_const_smul hg b]
    rfl

set_option maxHeartbeats 1400000 in
/-- Restriction to one compact chart core of a smooth section's value (`none`)
or one coordinate partial (`some a`) extends continuously to angular Sobolev
order at least `dim Γ + 3`. -/
theorem AnnularChartCover.exists_uniformChartJetCLM (C : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {s : ℕ} (hs : l + 3 ≤ s)
    (i : Fin C.count) (direction : Option (Fin l)) :
    ∃ T : LinkSobolev A s →L[ℝ] (C.curvatureChartCore i →ᵇ Vec d),
      ∀ (u : SmoothNormalSection A) (p : C.curvatureChartCore i),
        T (smoothLinkSobolev A hsphere s u) p =
          match direction with
          | none => (u.val (A.param (C.index i) p)).val
          | some a => chartPartial a (fun q => (u.val (A.param (C.index i) q)).val) p := by
  let K := C.curvatureChartCore i
  have hK : K ⊆ (A.param (C.index i)).source := by
    apply (closedBall_subset_closedBall ?_).trans (C.good i).2
    linarith only [(C.good i).1]
  let B := C.angularC2SobolevConstant hsphere
  have hB := C.angularC2SobolevConstant_nonneg hsphere
  let J := smoothLinkSobolev A hsphere (l + 3)
  have hjet (u : SmoothNormalSection A) (p : K) (m : ℕ) (hm : m ≤ 2) :
      ‖iteratedFDeriv ℝ m (fun q => (u.val (A.param (C.index i) q)).val) (p : Vec l)‖ ≤
        B * ‖J u‖ := by
    let field (θ : Γ) : Vec d := (u.val θ).val
    have hp : (p : Vec l) ∈ closedBall (C.center i) (C.radius i) := p.property
    change ‖iteratedFDeriv ℝ m (fun q => field (A.param (C.index i) q)) (p : Vec l)‖ ≤ B * ‖J u‖
    have h₁ := C.norm_chartJet_le_angularC2Norm field i (p := (p : Vec l)) hp (j := m) hm
    have h₂ : C.angularC2Norm field ≤ ENNReal.ofReal (B * ‖J u‖) :=
      C.angularC2Norm_le_sobolev hsphere u
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB (norm_nonneg (J u)))).mp (h₁.trans h₂)
  have hpoint (u : SmoothNormalSection A) (p : K) :
      ‖smoothSectionChartJet (C.index i) direction u (p : Vec l)‖ ≤ B * ‖J u‖ := by
    cases direction with
    | none => simpa only [smoothSectionChartJet, norm_iteratedFDeriv_zero] using hjet u p 0 (by decide)
    | some a =>
      change ‖fderiv ℝ (fun q => (u.val (A.param (C.index i) q)).val) (p : Vec l)
        (EuclideanSpace.single a 1)‖ ≤ B * ‖J u‖
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have h := hjet u p 1 (by decide)
      rw [norm_iteratedFDeriv_one] at h
      simpa only [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one] using h
  let f (u : SmoothNormalSection A) : K →ᵇ Vec d :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p => smoothSectionChartJet (C.index i) direction u (p : Vec l))
      (((smoothSectionChartJet_continuousOn (C.index i) direction u).mono hK).domRestrict)
      (B * ‖J u‖) (hpoint u)
  obtain ⟨T, hT⟩ := exists_sobolev_extension hsphere (l + 3) f
    (fun u => (BoundedContinuousFunction.norm_le (mul_nonneg hB (norm_nonneg _))).mpr (hpoint u)) (by
      intro a b u v
      apply BoundedContinuousFunction.ext
      intro p
      exact smoothSectionChartJet_linear (C.index i) direction (hK p.property) a b u v)
  refine ⟨T.comp (lowerLinkSobolevCLM A hs), fun u p => ?_⟩
  rw [ContinuousLinearMap.comp_apply, lowerLinkSobolevCLM_smoothLinkSobolev, hT]
  change smoothSectionChartJet (C.index i) direction u (p : Vec l) = _
  cases direction <;> rfl

/-- The decoder's uniform angular jets are analytic whenever the same smooth
normal sections form an analytic spine trace in the indicated Sobolev norm. -/
theorem AnnularChartCover.analyticAngularFirstJetsOn_of_sobolev_trace (C : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {s : ℕ} (hs : l + 3 ≤ s) {S : Set (Vec n)}
    {u : Vec n → SmoothNormalSection A}
    (hu : AnalyticOnNhd ℝ (fun y => smoothLinkSobolev A hsphere s (u y)) S) :
    AnalyticAngularFirstJetsOn C (fun y θ => (u y).val θ |>.val) S := by
  choose T hT using C.exists_uniformChartJetCLM hsphere hs
  refine ⟨fun j y => T j none (smoothLinkSobolev A hsphere s (u y)),
    fun j a y => T j (some a) (smoothLinkSobolev A hsphere s (u y)),
    fun j y hy => ((T j none).analyticAt _).comp (hu y hy),
    fun j a y hy => ((T j (some a)).analyticAt _).comp (hu y hy), ?_⟩
  intro y _ j p
  exact ⟨hT j none (u y) p, fun a => hT j (some a) (u y) p⟩

end

end Schauder.Analyticity
