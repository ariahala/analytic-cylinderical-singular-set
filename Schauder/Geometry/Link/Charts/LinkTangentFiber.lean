import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge
import TauCeti.Analysis.InnerProductSpace.RangeProjection

/-! The curve-defined tangent fiber in the regular atlas. -/

namespace Schauder

open Filter Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The differentiable curves in a set recover the range of a regular
embedded chart derivative. -/
theorem linkVelocities_eq_range_of_regularChart (X : OpenPartialHomeomorph (Vec l) Γ)
    {p : Vec l} (hp : p ∈ X.source)
    (hcd : ContDiffAt ℝ 2 (fun q : Vec l => (X q).val) p)
    (hreg : Function.Injective (fderiv ℝ (fun q : Vec l => (X q).val) p)) :
    linkVelocities Γ (X p) = Set.range (fderiv ℝ (fun q : Vec l => (X q).val) p) := by
  classical
  let f (q : Vec l) := (X q).val
  let J := fderiv ℝ f p
  have hf : HasFDerivAt f J p := (hcd.differentiableAt (by norm_num)).hasFDerivAt
  ext v
  constructor
  · rintro ⟨c, hc₀, hcΓ, hc⟩
    let γ (t : ℝ) : Γ := ⟨c t, hcΓ t⟩
    have hγ₀ : γ 0 = X p := Subtype.ext hc₀
    have hγ : ContinuousAt γ 0 := hc.continuousAt.codRestrict hcΓ
    have hη₀ : X.symm (γ 0) = p := hγ₀ ▸ X.left_inv hp
    have ht₀ : γ 0 ∈ X.target := hγ₀ ▸ X.map_source hp
    have hη : ContinuousAt (fun t => X.symm (γ t)) 0 :=
      (X.continuousAt_symm ht₀).comp hγ
    let L := J.toLinearMap.leftInverse.toContinuousLinearMap
    have hL (w : Vec l) : L (J w) = w :=
      LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hreg) w
    let g := L ∘ f
    have hg : ContDiffAt ℝ 2 g p := L.contDiff.contDiffAt.comp p hcd
    let idE := ContinuousLinearEquiv.refl ℝ (Vec l)
    have hD : HasFDerivAt g idE.toContinuousLinearMap p := by
      convert L.hasFDerivAt.comp p hf using 1
      apply ContinuousLinearMap.ext
      intro w
      exact (hL w).symm
    have h₂ : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
    let e := hg.toOpenPartialHomeomorph g hD h₂
    have hep : p ∈ e.source := hg.mem_toOpenPartialHomeomorph_source hD h₂
    have heInv : ContDiffAt ℝ 2 e.symm (g p) := hg.to_localInverse hD h₂
    have hcL : HasDerivAt (fun t => L (c t)) (L v) 0 :=
      L.hasFDerivAt.comp_hasDerivAt 0 hc
    have hcL₀ : L (c 0) = g p := congrArg L hc₀
    have heInv' : DifferentiableAt ℝ e.symm (L (c 0)) := by
      rw [hcL₀]
      exact heInv.differentiableAt (by norm_num)
    let w := fderiv ℝ e.symm (L (c 0)) (L v)
    have hη' : HasDerivAt (fun t => X.symm (γ t)) w 0 := by
      apply (heInv'.hasFDerivAt.comp_hasDerivAt 0 hcL).congr_of_eventuallyEq
      have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), X.symm (γ t) ∈ e.source := by
        apply hη
        change e.source ∈ 𝓝 (X.symm (γ 0))
        rw [hη₀]
        exact e.open_source.mem_nhds hep
      have htarget : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ X.target := hγ (X.open_target.mem_nhds ht₀)
      filter_upwards [hmem, htarget] with t ht htx
      have hcomp : e (X.symm (γ t)) = L (c t) :=
        congrArg (fun θ : Γ => L θ.val) (X.right_inv htx)
      change X.symm (γ t) = e.symm (L (c t))
      rw [← hcomp, e.left_inv ht]
    have hf' : HasFDerivAt f J (X.symm (γ 0)) := by rw [hη₀]; exact hf
    have hcircle : HasDerivAt c (J w) 0 := by
      apply (hf'.comp_hasDerivAt 0 hη').congr_of_eventuallyEq
      filter_upwards [hγ (X.open_target.mem_nhds ht₀)] with t ht
      exact (congrArg Subtype.val (X.right_inv ht)).symm
    exact ⟨w, hcircle.unique hc⟩
  · rintro ⟨w, rfl⟩
    let tline (t : ℝ) := p + t • w
    let c (t : ℝ) : Vec d :=
      if tline t ∈ X.source then f (tline t) else f p
    have hline₀ : tline 0 = p := by simp [tline]
    have hline : HasDerivAt tline w 0 := by
      simpa only [tline, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
    have hdf : HasFDerivAt f J (tline 0) := by rw [hline₀]; exact hf
    refine ⟨c, by simp [c, hline₀, f], ?_, ?_⟩
    · intro t
      by_cases ht : tline t ∈ X.source <;> simp [c, ht, f]
    · apply (hdf.comp_hasDerivAt 0 hline).congr_of_eventuallyEq
      have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), tline t ∈ X.source := by
        apply hline.continuousAt
        rw [hline₀]
        exact X.open_source.mem_nhds hp
      filter_upwards [hnear] with t ht
      simp [c, ht]

/-- The differentiable curves in the link recover exactly the range of an
embedded atlas chart derivative. -/
theorem LinkAtlas.linkVelocities_eq_range_chartDerivative (A : LinkAtlas l Γ)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) :
    linkVelocities Γ (A.param i p) =
      Set.range (fderiv ℝ (fun q : Vec l => ((A.param i) q).val) p) :=
  linkVelocities_eq_range_of_regularChart (A.param i) hp
    ((A.smooth_param i 2).contDiffAt ((A.param i).open_source.mem_nhds hp))
    (A.regular_param i p hp)

/-- The tangent fiber is the derivative range in a regular embedded chart. -/
theorem linkTangentFiber_eq_range_of_regularChart (X : OpenPartialHomeomorph (Vec l) Γ)
    {p : Vec l} (hp : p ∈ X.source)
    (hcd : ContDiffAt ℝ 2 (fun q : Vec l => (X q).val) p)
    (hreg : Function.Injective (fderiv ℝ (fun q : Vec l => (X q).val) p)) :
    linkTangentFiber Γ (X p) = (fderiv ℝ (fun q : Vec l => (X q).val) p).toLinearMap.range := by
  rw [linkTangentFiber, linkVelocities_eq_range_of_regularChart X hp hcd hreg]
  exact Submodule.span_eq (fderiv ℝ (fun q : Vec l => (X q).val) p).toLinearMap.range

/-- The tangent submodule agrees with the span given by the chart derivative. -/
theorem LinkAtlas.linkTangentFiber_eq_range_chartDerivative (A : LinkAtlas l Γ)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) :
    linkTangentFiber Γ (A.param i p) =
      (fderiv ℝ (fun q : Vec l => ((A.param i) q).val) p).toLinearMap.range := by
  rw [linkTangentFiber, A.linkVelocities_eq_range_chartDerivative hp]
  exact Submodule.span_eq (fderiv ℝ (fun q : Vec l => ((A.param i) q).val) p).toLinearMap.range

/-- In the induced manifold, the curve-defined tangent is exactly the range
of the derivative of the inclusion into the ambient Euclidean space. -/
theorem LinkAtlas.linkTangentFiber_eq_range_mfderiv (A : LinkAtlas l Γ) (θ : Γ) :
    letI := A.chartedSpace
    linkTangentFiber Γ θ =
      (mfderiv (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec d)) (Subtype.val : Γ → Vec d) θ).toLinearMap.range := by
  let _ := A.chartedSpace
  let i := (A.covers θ).choose
  let p := (A.param i).symm θ
  have hp : p ∈ (A.param i).source := (A.param i).map_target (A.covers θ).choose_spec
  have hθ : (A.param i) p = θ := (A.param i).right_inv (A.covers θ).choose_spec
  let f (q : Vec l) := ((A.param i) q).val
  have hf : DifferentiableAt ℝ f p :=
    ((A.smooth_param i 1).contDiffAt ((A.param i).open_source.mem_nhds hp)).differentiableAt (by norm_num)
  have hD : HasMFDerivAt (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec d)) (Subtype.val : Γ → Vec d) θ
      (fderiv ℝ f p) := by
    refine ⟨continuous_subtype_val.continuousAt, ?_⟩
    change HasFDerivWithinAt f (fderiv ℝ f p) _ p
    exact hf.hasFDerivAt.hasFDerivWithinAt
  rw [hD.mfderiv, ← hθ]
  exact A.linkTangentFiber_eq_range_chartDerivative hp

/-- The spherical normal fiber removes both the radial vector and the
range of the manifold derivative of the inclusion. -/
theorem LinkAtlas.sphericalNormalFiber_eq_orthogonal (A : LinkAtlas l Γ) (θ : Γ) :
    letI := A.chartedSpace
    sphericalNormalFiber Γ θ = ((ℝ ∙ θ.val) ⊔
      (mfderiv (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec d)) (Subtype.val : Γ → Vec d) θ).toLinearMap.range)ᗮ := by
  let _ := A.chartedSpace
  rw [sphericalNormalFiber, Submodule.span_insert, ← linkTangentFiber, A.linkTangentFiber_eq_range_mfderiv]

/-- Chartwise smooth normal sections are smooth ambient-vector-valued maps
on the induced link manifold. -/
theorem SmoothNormalSection.contMDiff_ambient (A : LinkAtlas l Γ) (u : SmoothNormalSection A) :
    letI := A.chartedSpace
    ContMDiff (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec d)) ∞ (fun θ : Γ => (u.val θ).val) := by
  let _ := A.chartedSpace
  intro θ
  let i := (A.covers θ).choose
  let X := A.param i
  have hθ : θ ∈ X.target := (A.covers θ).choose_spec
  let p := X.symm θ
  have hp : p ∈ X.source := X.map_target hθ
  let f (q : Vec l) := (u.val (X q)).val
  have hf (j : ℕ) : ContDiffAt ℝ j f p :=
    (u.property i j).contDiffAt (X.open_source.mem_nhds hp)
  apply contMDiffAt_iff.mpr
  refine ⟨?_, ?_⟩
  · have hc : ContinuousAt (fun a : Γ => f (X.symm a)) θ :=
      ((hf 0).continuousAt).comp (X.continuousAt_symm hθ)
    apply hc.congr
    filter_upwards [X.open_target.mem_nhds hθ] with a ha
    change f (X.symm a) = (u.val a).val
    unfold f
    rw [X.right_inv ha]
  · change ContDiffWithinAt ℝ ∞ f _ p
    exact (contDiffAt_infty.mpr hf).contDiffWithinAt

/-- At unit radius the embedded cone chart differentiates to the radial
direction and the derivative of the link parametrization. -/
theorem LinkAtlas.fderiv_coneChart_apply (A : LinkAtlas l Γ) {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source) (a : ℝ) (v : Vec l) :
    let f (q : Vec l) := ((A.param i) q).val
    let F (q : ℝ × Vec l) := q.1 • f q.2
    fderiv ℝ F (1, p) (a, v) = a • f p + fderiv ℝ f p v := by
  intro f F
  let fst := ContinuousLinearMap.fst ℝ ℝ (Vec l)
  let snd := ContinuousLinearMap.snd ℝ ℝ (Vec l)
  let J := fderiv ℝ f p
  have hf : HasFDerivAt f J p :=
    ((A.smooth_param i 1).contDiffAt ((A.param i).open_source.mem_nhds hp)).differentiableAt
      (by norm_num) |>.hasFDerivAt
  have hfst : HasFDerivAt (Prod.fst : ℝ × Vec l → ℝ) fst (1, p) := fst.hasFDerivAt
  have hf_snd : HasFDerivAt (f ∘ (Prod.snd : ℝ × Vec l → Vec l)) (J.comp snd) (1, p) :=
    hf.comp (1, p) snd.hasFDerivAt
  have hF : HasFDerivAt F (J.comp snd + fst.smulRight (f p)) (1, p) := by
    have h := hfst.smul hf_snd
    change HasFDerivAt F ((1 : ℝ) • J.comp snd + fst.smulRight (f p)) (1, p) at h
    rw [one_smul] at h
    exact h
  rw [hF.fderiv, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply]
  change J v + a • f p = _
  exact add_comm _ _

/-- The spherical normal fiber is the Euclidean normal of the embedded
cone chart at unit radius. -/
theorem LinkAtlas.sphericalNormalFiber_eq_orthogonal_coneChart (A : LinkAtlas l Γ)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) :
    let f (q : Vec l) := ((A.param i) q).val
    let F (q : ℝ × Vec l) := q.1 • f q.2
    sphericalNormalFiber Γ (A.param i p) = (fderiv ℝ F (1, p)).toLinearMap.rangeᗮ := by
  intro f F
  let J := fderiv ℝ f p
  let K := fderiv ℝ F (1, p)
  have hRange : K.toLinearMap.range = (ℝ ∙ f p) ⊔ J.toLinearMap.range := by
    ext w
    constructor
    · rintro ⟨⟨a, v⟩, rfl⟩
      change K (a, v) ∈ (ℝ ∙ f p) ⊔ J.toLinearMap.range
      rw [show K (a, v) = a • f p + J v from A.fderiv_coneChart_apply hp a v]
      exact Submodule.mem_sup.mpr ⟨a • f p, Submodule.mem_span_singleton.mpr ⟨a, rfl⟩,
        J v, ⟨v, rfl⟩, rfl⟩
    · intro hw
      obtain ⟨u, hu, y, ⟨v, rfl⟩, huv⟩ := Submodule.mem_sup.mp hw
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
      exact ⟨(a, v), (A.fderiv_coneChart_apply hp a v).trans huv⟩
  change _ = K.toLinearMap.rangeᗮ
  rw [hRange, sphericalNormalFiber, Submodule.span_insert, ← linkTangentFiber,
    A.linkTangentFiber_eq_range_chartDerivative hp]

/-- The radial direction is orthogonal to the link chart derivative for a
link contained in the unit sphere. -/
theorem LinkAtlas.inner_chartDerivative_radial_eq_zero (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source) (v : Vec l) :
    let f (q : Vec l) := ((A.param i) q).val
    ⟪f p, fderiv ℝ f p v⟫_ℝ = 0 := by
  intro f
  have hf : DifferentiableAt ℝ f p :=
    ((A.smooth_param i 1).contDiffAt ((A.param i).open_source.mem_nhds hp)).differentiableAt (by norm_num)
  have hconst : (fun q => ‖f q‖ ^ 2) = fun _ => (1 : ℝ) := by
    funext q
    rw [show ‖f q‖ = 1 from hsphere ((A.param i) q), one_pow]
  have h := congrArg (fun L : Vec l →L[ℝ] ℝ => L v) (hf.hasFDerivAt.norm_sq).fderiv
  have hzero : fderiv ℝ (fun _ : Vec l => (1 : ℝ)) p = 0 :=
    (hasFDerivAt_const (x := p) (1 : ℝ)).fderiv
  rw [hconst, hzero, ContinuousLinearMap.zero_apply, two_nsmul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h
  linarith

/-- The parametrization of a regular link cone is an immersion at unit radius. -/
theorem LinkAtlas.injective_fderiv_coneChart (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source) :
    let f (q : Vec l) := ((A.param i) q).val
    let F (q : ℝ × Vec l) := q.1 • f q.2
    Function.Injective (fderiv ℝ F (1, p)) := by
  intro f F
  let J := fderiv ℝ f p
  let D := fderiv ℝ F (1, p)
  have hJ : Function.Injective J := A.regular_param i p hp
  have hnorm : ‖f p‖ = 1 := hsphere ((A.param i) p)
  intro x y hxy
  have hzero : D (x - y) = 0 := by
    rw [map_sub, show D x = D y from hxy, sub_self]
  obtain ⟨a, v, hav⟩ : ∃ a v, x - y = (a, v) :=
    ⟨(x - y).1, (x - y).2, rfl⟩
  rw [hav, show D (a, v) = a • f p + J v from A.fderiv_coneChart_apply hp a v] at hzero
  have hrad : a = 0 := by
    have h := congrArg (fun w => ⟪f p, w⟫_ℝ) hzero
    change ⟪f p, a • f p + J v⟫_ℝ = ⟪f p, 0⟫_ℝ at h
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm,
      one_pow, mul_one, A.inner_chartDerivative_radial_eq_zero hsphere hp v, add_zero, inner_zero_right] at h
    exact h
  have htan : v = 0 := by
    apply hJ
    simpa only [hrad, zero_smul, zero_add, map_zero] using hzero
  apply sub_eq_zero.mp
  change x - y = ((0 : ℝ), (0 : Vec l))
  simpa only [hrad, htan] using hav

/-- In regular chart coordinates, the orthogonal projection onto the
spherical normal fiber varies smoothly. -/
theorem LinkAtlas.contDiffAt_sphericalNormalProjection (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source) (m : ℕ) :
    ContDiffAt ℝ m (fun q => (sphericalNormalFiber Γ (A.param i q)).starProjection) p := by
  let f (q : Vec l) := ((A.param i) q).val
  let F (q : ℝ × Vec l) := q.1 • f q.2
  have hf : ContDiffAt ℝ (m + 1 : ℕ) f p :=
    (A.smooth_param i (m + 1)).contDiffAt ((A.param i).open_source.mem_nhds hp)
  have hfst : ContDiffAt ℝ (m + 1 : ℕ) (Prod.fst : ℝ × Vec l → ℝ) (1, p) :=
    contDiff_fst.contDiffAt
  have hsnd : ContDiffAt ℝ (m + 1 : ℕ) (Prod.snd : ℝ × Vec l → Vec l) (1, p) :=
    contDiff_snd.contDiffAt
  have hf' : ContDiffAt ℝ (m + 1 : ℕ) (f ∘ (Prod.snd : ℝ × Vec l → Vec l)) ((1 : ℝ), p) :=
    hf.comp ((1 : ℝ), p) hsnd
  have hF : ContDiffAt ℝ (m + 1 : ℕ) F (1, p) := hfst.smul hf'
  have hD : ContDiffAt ℝ m (fderiv ℝ F) (1, p) := hF.fderiv_right (by exact_mod_cast le_rfl)
  have hproj := hD.starProjection_orthogonal_range (A.injective_fderiv_coneChart hsphere hp)
  have hcoord : ContDiffAt ℝ m (fun q : Vec l => ((1 : ℝ), q)) p :=
    contDiffAt_const.prodMk contDiffAt_id
  apply (hproj.comp p hcoord).congr_of_eventuallyEq
  filter_upwards [(A.param i).open_source.mem_nhds hp] with q hq
  exact congrArg (fun W : Submodule ℝ (Vec d) => W.starProjection)
    (A.sphericalNormalFiber_eq_orthogonal_coneChart hq)

end

end Schauder
