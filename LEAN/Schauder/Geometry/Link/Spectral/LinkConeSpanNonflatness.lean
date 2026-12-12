import Schauder.Geometry.Link.Spectral.LinkTranslationIsolatedVertex

/-! # A nonflat cone link needs more than a tangent plane

If the whole link were contained in one cone-dimensional linear space,
every radial-tangent space would equal that space. Any nonzero link point
would then give a translation in the common kernel, contradicting the
isolated vertex. A finite sample retains this obstruction under small
perturbations of the link.
-/

namespace Schauder

open Set Metric
open scoped InnerProductSpace

variable {d l : ℕ} {Γ : Set (Vec d)}

private theorem linkTangentFiber_le_span (θ : Γ) :
    linkTangentFiber Γ θ ≤ Submodule.span ℝ Γ := by
  rw [linkTangentFiber, Submodule.span_le]
  intro v hv
  obtain ⟨c, _, hc, hder⟩ := hv
  let V := Submodule.span ℝ Γ
  let Q := Vᗮ.starProjection
  have hw (t : ℝ) : Q (c t) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff Vᗮ).mpr
      (Submodule.le_orthogonal_orthogonal V (Submodule.subset_span (hc t)))
  have hQ : Q ∘ c = fun _ => 0 := funext hw
  have hd : HasDerivAt (Q ∘ c) (Q v) 0 := Q.hasFDerivAt.comp_hasDerivAt 0 hder
  rw [hQ] at hd
  have hvzero : Q v = 0 := hd.deriv.symm.trans (hasDerivAt_const (0 : ℝ) (0 : Vec d)).deriv
  have hvorth : v ∈ Vᗮᗮ := (Submodule.starProjection_apply_eq_zero_iff Vᗮ).mp hvzero
  rwa [Submodule.orthogonal_orthogonal] at hvorth

private theorem finrank_radial_tangent (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (θ : Γ) :
    Module.finrank ℝ ((ℝ ∙ θ.val) ⊔ linkTangentFiber Γ θ : Submodule ℝ (Vec d)) = l + 1 := by
  obtain ⟨i, hi⟩ := A.covers θ
  let p := (A.param i).symm θ
  have hp : p ∈ (A.param i).source := (A.param i).map_target hi
  have he : A.param i p = θ := (A.param i).right_inv hi
  let F : ℝ × Vec l → Vec d := fun z => z.1 • (A.param i z.2).val
  let T := fderiv ℝ F (1, p)
  have hSphere : sphericalNormalFiber Γ θ = T.toLinearMap.rangeᗮ := by
    rw [← he]
    exact A.sphericalNormalFiber_eq_orthogonal_coneChart hp
  have hEq : (ℝ ∙ θ.val) ⊔ linkTangentFiber Γ θ = T.toLinearMap.range := by
    have hOrth := (sphericalNormalFiber_eq_orthogonal_radial_tangent θ).symm.trans hSphere
    simpa only [Submodule.orthogonal_orthogonal] using
      congrArg (fun V : Submodule ℝ (Vec d) => Vᗮ) hOrth
  have hT : Function.Injective T := A.injective_fderiv_coneChart hsphere hp
  rw [hEq, LinearMap.finrank_range_of_inj (f := T.toLinearMap) hT]
  simp [Vec, Nat.add_comm]

/-- A nonempty spherical link with an isolated singular cone vertex spans a
space of dimension strictly larger than the cone's tangent-plane dimension. -/
theorem finrank_span_gt_of_isolatedConeVertex (A : LinkAtlas l Γ)
    (hl : 0 < l) (hne : Γ.Nonempty) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hvertex : has_isolated_cone_vertex l Γ) :
    l + 1 < Module.finrank ℝ (Submodule.span ℝ Γ) := by
  by_contra! hdim
  let V := Submodule.span ℝ Γ
  have hEq (θ : Γ) : (ℝ ∙ θ.val) ⊔ linkTangentFiber Γ θ = V := by
    have hrad : ℝ ∙ θ.val ≤ V := (Submodule.span_singleton_le_iff_mem θ.val V).mpr
      (Submodule.subset_span θ.property)
    exact Submodule.eq_of_le_of_finrank_le (sup_le hrad (linkTangentFiber_le_span θ))
      ((show Module.finrank ℝ V ≤ l + 1 from hdim).trans_eq (finrank_radial_tangent A hsphere θ).symm)
  obtain ⟨x, hx⟩ := hne
  have hzero := (linkTranslationJetLinear_injective_iff A hsphere).mp
    (linkTranslationJetLinear_injective_of_isolatedVertex A hl ⟨x, hx⟩ hsphere hvertex) x
    (fun θ => by rw [hEq θ]; exact Submodule.subset_span hx)
  have hxnorm := hsphere ⟨x, hx⟩
  change ‖x‖ = 1 at hxnorm
  rw [hzero, norm_zero] at hxnorm
  exact zero_ne_one hxnorm

/-- The standing minimal cone hypotheses give the same strict span estimate. -/
theorem finrank_span_gt_of_minimalConeLink (A : LinkAtlas l Γ)
    (hl : 0 < l) (hcone : is_minimal_cone_link A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    l + 1 < Module.finrank ℝ (Submodule.span ℝ Γ) :=
  finrank_span_gt_of_isolatedConeVertex A hl hcone.1.1 hsphere hcone.2.2

/-- A finite collection of link points witnesses the strict span inequality
uniformly for sufficiently small perturbations of those points. -/
theorem exists_independent_link_sample_of_small_perturbation (A : LinkAtlas l Γ)
    (hl : 0 < l) (hcone : is_minimal_cone_link A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    ∃ (q : Fin (l + 2) → Γ) (δ : ℝ), 0 < δ ∧
      ∀ f : Γ → Vec d, (∀ i, dist (f (q i)) (q i).val < δ) →
        LinearIndependent ℝ (fun i => f (q i)) := by
  obtain ⟨g, hg, _, hgind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ Γ
  have hdim := finrank_span_gt_of_minimalConeLink A hl hcone hsphere
  let j := Fin.castLEEmb (show l + 2 ≤ Module.finrank ℝ (Submodule.span ℝ Γ) by omega)
  let q : Fin (l + 2) → Γ := fun i => ⟨g (j i), hg (j i)⟩
  have hind : LinearIndependent ℝ (fun i => (q i).val) := hgind.comp j j.injective
  have hOpen : IsOpen {v : Fin (l + 2) → Vec d | LinearIndependent ℝ v} :=
    isOpen_setOfPred_linearIndependent
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hind)
  exact ⟨q, δ, hδ, fun f hf => hBall (mem_ball.mpr ((dist_pi_lt_iff hδ).mpr hf))⟩

end Schauder
