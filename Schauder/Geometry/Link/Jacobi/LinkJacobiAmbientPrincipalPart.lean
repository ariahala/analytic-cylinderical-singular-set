import Schauder.Geometry.Link.Jacobi.LinkJacobiProjectionFormula
import Schauder.Geometry.Link.Jets.LinkProjectedSectionSecondDerivRecovery

/-! An ambient-coordinate principal part for the normal Jacobi operator. -/

namespace Schauder

open Filter
open scoped Topology InnerProductSpace

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem LinkAtlas.linkChartJet_two_eq_ambient (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source)
    (I : Fin 2 → Fin l) :
    let x := A.param i
    let P (q : Vec l) := (sphericalNormalFiber Γ (x q)).starProjection
    let f (q : Vec l) := (u.val (x q)).val
    let a := I 0
    let b := I 1
    linkChartJet x u.val 2 p I =
      chartPartial a (chartPartial b f) p -
        (chartPartial a (chartPartial b P) p) (f p) -
        (chartPartial b P p) (chartPartial a f p) -
        (chartPartial a P p) (chartPartial b f p) +
        P p ((chartPartial a P p) (chartPartial b f p)) -
        ∑ c : Fin l, linkChristoffel x p a b c • P p (chartPartial c f p) := by
  intro x P f a b
  have hP : ContDiffAt ℝ 2 P p := A.contDiffAt_sphericalNormalProjection hsphere hp 2
  have hf : ContDiffAt ℝ 2 f p := (u.property i 2).contDiffAt (x.open_source.mem_nhds hp)
  have hPfix : ∀ z, P p (P p z) = P p z := fun z =>
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
  have hfix : (fun q => P q (f q)) =ᶠ[𝓝 p] f :=
    Filter.Eventually.of_forall fun q =>
      Submodule.starProjection_eq_self_iff.mpr (u.val (x q)).property
  have hb : DifferentiableAt ℝ (chartPartial b f) p :=
    ((hf.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).differentiableAt (by decide)
  have hproduct :
      chartPartial a (fun q => P q (chartPartial b f q)) p =
        P p (chartPartial a (chartPartial b f) p) +
          (chartPartial a P p) (chartPartial b f p) := by
    exact congrArg (fun L : Vec l →L[ℝ] Vec d => L (EuclideanSpace.single a 1))
      (fderiv_clm_apply (hP.differentiableAt (by decide)) hb)
  have hcomp :
      chartPartial a (chartPartial b f) p - P p (chartPartial a (chartPartial b f) p) =
        (chartPartial a (chartPartial b P) p) (f p) +
          (chartPartial b P p) (chartPartial a f p) +
          (chartPartial a P p) (chartPartial b f p) :=
    sub_projected_second_fderiv_eq_of_eventually_fixed hP hf hfix
      (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
  have hprojected :
      P p (chartPartial a (chartPartial b f) p) =
        chartPartial a (chartPartial b f) p -
          (chartPartial a (chartPartial b P) p) (f p) -
          (chartPartial b P p) (chartPartial a f p) -
          (chartPartial a P p) (chartPartial b f p) := by
    calc
      _ = chartPartial a (chartPartial b f) p -
          (chartPartial a (chartPartial b f) p - P p (chartPartial a (chartPartial b f) p)) := by
        abel
      _ = _ := by rw [hcomp]; abel
  calc
    _ = P p (chartPartial a (fun q => P q (chartPartial b f q)) p) -
          ∑ c : Fin l, linkChristoffel x p a b c • P p (chartPartial c f p) :=
      linkChartJet_two_eq x u.val p I
    _ = _ := by rw [hproduct, map_add, hPfix, hprojected]

/-- On ambient chart values of normal sections, the rough Laplacian has
the scalar inverse-metric Hessian on every ambient component. All derivatives
of the normal projection enter at order at most one in the section. -/
theorem LinkAtlas.linkNormalLaplacianAt_eq_ambient_principal_part (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A)
    (i : Fin A.count) (p : (A.param i).source) :
    let x := A.param i
    let P (q : Vec l) := (sphericalNormalFiber Γ (x q)).starProjection
    let f (q : Vec l) := (u.val (x q)).val
    linkNormalLaplacianAt A u i p =
      ∑ I : Fin 2 → Fin l, (linkChartMetric x p.val)⁻¹ (I 0) (I 1) •
        (chartPartial (I 0) (chartPartial (I 1) f) p.val -
          (chartPartial (I 0) (chartPartial (I 1) P) p.val) (f p.val) -
          (chartPartial (I 1) P p.val) (chartPartial (I 0) f p.val) -
          (chartPartial (I 0) P p.val) (chartPartial (I 1) f p.val) +
          P p.val ((chartPartial (I 0) P p.val) (chartPartial (I 1) f p.val)) -
          ∑ c : Fin l, linkChristoffel x p.val (I 0) (I 1) c •
            P p.val (chartPartial c f p.val)) := by
  intro x P f
  rw [A.linkNormalLaplacianAt_trace]
  exact Finset.sum_congr rfl fun I _ =>
    congrArg ((linkChartMetric x p.val)⁻¹ (I 0) (I 1) • ·)
      (A.linkChartJet_two_eq_ambient hsphere u p.property I)

end

end Schauder
