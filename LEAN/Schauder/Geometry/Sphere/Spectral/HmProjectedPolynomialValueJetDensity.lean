import Schauder.Geometry.Sphere.Spectral.HmProjectedPolynomialValueJetApproximation

namespace Schauder

open MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

noncomputable section

private theorem hm_poly_density_contDiffOn_coord {a : ℕ} {s : Set (Vec 3)}
    {f : Vec 3 → Vec 3} (hf : ContDiffOn ℝ a f s) (j : Fin 3) :
    ContDiffOn ℝ a (fun x => f x j) s := by
  let L : Vec 3 →ₗ[ℝ] ℝ :=
    { toFun := fun x => x j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.toContinuousLinearMap.contDiff.comp_contDiffOn hf

private theorem hm_poly_density_contDiffOn_assemble {a : ℕ} {s : Set (Vec 3)}
    {f : Vec 3 → Fin 3 → ℝ} (hf : ∀ j, ContDiffOn ℝ a (fun x => f x j) s) :
    ContDiffOn ℝ a (fun x => WithLp.toLp 2 (f x)) s := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] Vec 3 :=
    { toFun := WithLp.toLp 2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.toContinuousLinearMap.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hf)

private theorem hm_poly_density_contDiffOn_eval (a : ℕ) (s : Set (Vec 3))
    (q : MvPolynomial (Fin 3) ℝ) :
    ContDiffOn ℝ a (fun x : Vec 3 => MvPolynomial.eval (fun j => x j) q) s := by
  have hid : ContDiffOn ℝ a (fun x : Vec 3 => x) s := contDiffOn_id
  induction q using MvPolynomial.induction_on
  · rename_i r
    simpa only [MvPolynomial.eval_C] using
      (contDiffOn_const : ContDiffOn ℝ a (fun _ : Vec 3 => r) s)
  · rename_i p q hp hq
    simpa only [MvPolynomial.eval_add] using hp.add hq
  · rename_i p j hp
    simpa only [MvPolynomial.eval_mul, MvPolynomial.eval_X] using
      hp.mul (hm_poly_density_contDiffOn_coord hid j)

private theorem hm_poly_density_continuous_of_chart_smooth
    (P : LinkAtlas 2 hmSphere) (u : hmSphere → Vec 3)
    (hsmooth : ∀ (i : Fin P.count) (a : ℕ),
      ContDiffOn ℝ a (fun p => u ((P.param i) p)) (P.param i).source) :
    Continuous u := by
  first
  | exact P.continuous_of_contDiffOn hsmooth
  | refine continuous_iff_continuousAt.mpr fun θ => ?_
    have hcover : ∃ i : Fin P.count, θ ∈ (P.param i).target := by
      clear hsmooth u
      cases P
      first
      | solve_by_elim
      | simp_all only [Set.eq_univ_iff_forall, Set.mem_iUnion, Set.mem_univ,
          forall_const]
        done
      | dsimp [LinkAtlas.param] at *
        simp_all only [Set.eq_univ_iff_forall, Set.mem_iUnion, Set.mem_univ,
          forall_const]
        done
      | grind [Set.eq_univ_iff_forall, Set.mem_iUnion, Set.mem_image,
          OpenPartialHomeomorph.map_source]
    obtain ⟨i, hθ⟩ := hcover
    let e := P.param i
    have he : ContinuousOn (fun p => u (e p)) e.source :=
      (hsmooth i 0).continuousOn
    have hmaps : Set.MapsTo e.symm e.target e.source := by
      intro x hx
      exact e.map_target hx
    have hcomp : ContinuousOn (fun x => u (e (e.symm x))) e.target :=
      he.comp e.symm.continuousOn hmaps
    have hu : ContinuousOn u e.target := by
      apply hcomp.congr
      intro x hx
      exact (congrArg u (e.right_inv hx)).symm
    exact (hu θ hθ).continuousAt (e.open_target.mem_nhds hθ)

/-- Projected polynomial fields generate the completed tangent value space. -/
theorem LinkAtlas.closedSpan_hmProjectedPolynomial_valueJets
    (P : LinkAtlas 2 hmSphere) :
    (Submodule.span ℝ
      {v : LinkJetL2 P 0 | ∃ F : Fin 3 → MvPolynomial (Fin 3) ℝ,
        ∀ t : LinkJetIndex P 0, ∀ᵐ p ∂(volume : Measure (Vec 2)),
          (v t) p = hmWeightedJet P
            (fun θ => hmTangentProjection θ
              (WithLp.toLp 2 (fun a : Fin 3 => MvPolynomial.eval (fun b => θ.val b) (F a))))
            t p}).topologicalClosure = hmTangentSobolevSubspace P 0 := by
  let polynomialJets : Set (LinkJetL2 P 0) :=
    {v | ∃ F : Fin 3 → MvPolynomial (Fin 3) ℝ,
      ∀ t : LinkJetIndex P 0, ∀ᵐ p ∂(volume : Measure (Vec 2)),
        (v t) p = hmWeightedJet P
          (fun θ => hmTangentProjection θ
            (WithLp.toLp 2 (fun a : Fin 3 => MvPolynomial.eval (fun b => θ.val b) (F a))))
          t p}
  let smoothJets : Set (LinkJetL2 P 0) :=
    {v | ∃ u : hmSphere → Vec 3,
      (∀ θ : hmSphere, ⟪u θ, θ.val⟫_ℝ = 0) ∧
      (∀ (i : Fin P.count) (a : ℕ),
        ContDiffOn ℝ a (fun p => u ((P.param i) p)) (P.param i).source) ∧
      ∀ t : LinkJetIndex P 0, ∀ᵐ p ∂(volume : Measure (Vec 2)),
        (v t) p = hmWeightedJet P u t p}
  change (Submodule.span ℝ polynomialJets).topologicalClosure =
    (Submodule.span ℝ smoothJets).topologicalClosure
  apply le_antisymm
  · apply Submodule.topologicalClosure_mono
    apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨F, hF⟩ := hv
    let f (x : Vec 3) : Vec 3 :=
      WithLp.toLp 2 (fun a : Fin 3 =>
        MvPolynomial.eval (fun b : Fin 3 => x b) (F a))
    let U (θ : hmSphere) : Vec 3 := hmTangentProjection θ (f θ.val)
    have hFcont (a : ℕ) : ContDiff ℝ a (fun x : Vec 3 =>
        f x - ⟪f x, x⟫_ℝ • x) := by
      have hf : ContDiffOn ℝ a f Set.univ :=
        hm_poly_density_contDiffOn_assemble
          (fun j => hm_poly_density_contDiffOn_eval a Set.univ (F j))
      have hid : ContDiffOn ℝ a (fun x : Vec 3 => x) Set.univ := contDiffOn_id
      apply contDiffOn_univ.mp
      exact hf.sub ((hf.inner ℝ hid).smul hid)
    have htan (θ : hmSphere) : ⟪U θ, θ.val⟫_ℝ = 0 := by
      have hθ : θ.val ∈ Metric.sphere (0 : Vec 3) 1 := θ.property
      have hunit : ‖θ.val‖ = 1 := by
        simpa only [dist_zero_right] using Metric.mem_sphere.mp hθ
      have hself : ⟪θ.val, θ.val⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, hunit, one_pow]
      change ⟪hmTangentProjection θ (f θ.val), θ.val⟫_ℝ = 0
      rw [hmTangentProjection, inner_sub_left, real_inner_smul_left, hself, mul_one, sub_self]
    have hUsmooth (i : Fin P.count) (a : ℕ) :
        ContDiffOn ℝ a (fun p => U ((P.param i) p)) (P.param i).source := by
      let x (p : Vec 2) : Vec 3 := ((P.param i) p).val
      have hx : ContDiffOn ℝ a x (P.param i).source := by
        letI := P.chartedSpace
        intro p hp
        have hm : ContMDiffAt (𝓘(ℝ, Vec 2)) (𝓘(ℝ, Vec 3)) ∞ x p :=
          (P.contMDiff_subtype_val ((P.param i) p)).comp p (P.contMDiffAt_param hp)
        exact (contDiffAt_infty.mp (contMDiffAt_iff_contDiffAt.mp hm) a).contDiffWithinAt
      change ContDiffOn ℝ a
        (fun p => (f (x p) - ⟪f (x p), x p⟫_ℝ • x p)) (P.param i).source
      exact (hFcont a).comp_contDiffOn hx
    refine Submodule.subset_span ?_
    refine ⟨U, htan, hUsmooth, hF⟩
  · change closure (Submodule.span ℝ smoothJets : Set (LinkJetL2 P 0)) ⊆
      closure (Submodule.span ℝ polynomialJets : Set (LinkJetL2 P 0))
    apply closure_minimal
    · change Submodule.span ℝ smoothJets ≤ (Submodule.span ℝ polynomialJets).topologicalClosure
      apply Submodule.span_le.mpr
      intro v hv
      obtain ⟨u, htan, hsmooth, hrepr⟩ := hv
      have hu : Continuous u := hm_poly_density_continuous_of_chart_smooth P u hsmooth
      change v ∈ closure (Submodule.span ℝ polynomialJets : Set (LinkJetL2 P 0))
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨c, w, hw, hnorm⟩ :=
        P.exists_hmProjectedPolynomial_valueJet_norm_sub_lt u hu htan v hrepr hε
      have hwPolynomial : w ∈ polynomialJets := ⟨c, hw⟩
      refine ⟨w, Submodule.subset_span hwPolynomial, ?_⟩
      first
      | simpa only [dist_eq_norm] using hnorm
      | simpa only [dist_comm w v, dist_eq_norm] using hnorm
    · exact isClosed_closure

end

end Schauder
