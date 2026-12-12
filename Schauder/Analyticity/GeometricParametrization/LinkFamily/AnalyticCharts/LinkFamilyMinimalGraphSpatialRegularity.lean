import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkChartHigherSchauder
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyC2MinimalHolderHeight
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyMinimalGraphSpatialCoefficients

/-! # A third spatial derivative for small minimal normal graphs -/

namespace Schauder.Analyticity

open Metric Set TauCeti.PDE
open scoped NNReal Topology

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- A C² solution of the scalar-principal chart system is C³ on a smaller
ball when its Hessian and the first derivatives of its data are Hölder. -/
theorem contDiffOn_three_of_elliptic_chart_equation {n : ℕ}
    {c : Vec (n + 1)} {r lam Λ : ℝ} {β H : ℝ≥0} (hr : 0 < r) (hβ : 0 < β) (hβ₁ : β < 1)
    {u F : Vec (n + 1) → Vec d} {a : Fin (n + 1) → Fin (n + 1) → Vec (n + 1) → ℝ}
    (hu : ContDiffOn ℝ 2 u (ball c (4 * r)))
    (ha : ∀ i j, ContDiffOn ℝ 1 (a i j) (ball c (4 * r)))
    (hF : ContDiffOn ℝ 1 F (ball c (4 * r)))
    (hH : HolderOnWith H β (iteratedFDeriv ℝ 2 u) (closedBall c (3 * r)))
    (hDa : ∀ i j, ∃ K, HolderOnWith K β (fderiv ℝ (a i j)) (closedBall c (3 * r)))
    (hDF : ∃ K, HolderOnWith K β (fderiv ℝ F) (closedBall c (3 * r)))
    (heq : ∀ x ∈ closedBall c (3 * r), ∑ i, ∑ j, a i j x • chartPartial i (chartPartial j u) x = F x)
    (hell : UniformlyEllipticOn (ball c (2 * r)) (fun x => Matrix.of fun i j => a i j x) lam Λ) :
    ContDiffOn ℝ 3 u (ball c (r / 2)) :=
  (contDiffOn_three_and_holderOnWith_of_elliptic_chart_equation hr hβ hβ₁
    hu ha hF hH hDa hDF heq hell).1

/-- A single first-jet threshold on a compact part of a base chart suffices for
all geometric C² minimal competitors to have a continuous third derivative
throughout its interior. -/
theorem exists_c2MinimalLinkGraph_contDiffOn_three
    (A : LinkAtlas l Γ) (hmin : is_minimal_spherical_link A) (i : Fin A.count)
    {K : Set (Vec l)} (hK : IsCompact K) (hsub : K ⊆ (A.param i).source) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : NormalSection Γ, isC2MinimalLinkGraph A v →
      let u := fun x => (v (A.param i x)).val
      (∀ x ∈ K, ‖u x‖ < δ ∧ ‖fderiv ℝ u x‖ < δ) → ContDiffOn ℝ 3 u (interior K) := by
  cases l with
  | zero =>
    refine ⟨1, zero_lt_one, fun v _ => ?_⟩
    intro u _
    exact contDiffOn_const.congr fun x _ => congrArg u (Subsingleton.elim x 0)
  | succ n =>
    have hunit (θ : Γ) : ‖θ.val‖ = 1 := by
      simpa only [dist_zero_right] using Metric.mem_sphere.mp (hmin.2.1 θ.property)
    obtain ⟨s, hs, hess⟩ := exists_c2MinimalLinkGraph_holder_hessian_on_compact A hmin i hK hsub
    obtain ⟨t, ht, eqn⟩ := c2MinimalLinkGraph_height_scalar_equation A hmin i hK hsub
    obtain ⟨g, hg, gap⟩ := uniform_normalGraph_projection_gap_lt_one A hunit i hK hsub
    obtain ⟨e, lam, Λ, he, hlam, _, ell⟩ :=
      uniform_normalGraph_inverseMetric_bounds_of_differentiableAt A hunit i hK hsub
    let δ := min (min s t) (min g e)
    refine ⟨δ, lt_min (lt_min hs ht) (lt_min hg he), ?_⟩
    intro v hv u hsmall
    let a := fun (j k : Fin (n + 1)) (x : Vec (n + 1)) => (linkChartMetric (linkNormalGraphChart A v i) x)⁻¹ j k
    let F := c2MinimalLinkGraphChartRHS A v i
    let β : ℝ≥0 := 1/2
    have hβ : 0 < β := by norm_num [β]
    have hβ₁ : β < 1 := by norm_num [β]
    have hu : ContDiffOn ℝ 2 u (A.param i).source := (hv.2.2 i).1
    have hsm {c : ℝ} (hc : δ ≤ c) (x : Vec (n + 1)) (hx : x ∈ K) :
        ‖u x‖ < c ∧ ‖fderiv ℝ u x‖ < c :=
      ⟨(hsmall x hx).1.trans_le hc, (hsmall x hx).2.trans_le hc⟩
    have hd (x : Vec (n + 1)) (hx : x ∈ K) := (hu.contDiffAt ((A.param i).open_source.mem_nhds
      (hsub hx))).differentiableAt (by decide : (2 : WithTop ℕ∞) ≠ 0)
    have hs₀ : δ ≤ s := (min_le_left _ _).trans (min_le_left _ _)
    have ht₀ : δ ≤ t := (min_le_left _ _).trans (min_le_right _ _)
    have hg₀ : δ ≤ g := (min_le_right _ _).trans (min_le_left _ _)
    have he₀ : δ ≤ e := (min_le_right _ _).trans (min_le_right _ _)
    have hgap (x : Vec (n + 1)) (hx : x ∈ K) := gap v x hx (hd x hx) (hsm hg₀ x hx).1 (hsm hg₀ x hx).2
    have hb (x : Vec (n + 1)) (hx : x ∈ K) := ell v x hx (hd x hx) (hsm he₀ x hx).1 (hsm he₀ x hx).2
    have hell := uniformlyEllipticOn_chartMatrix (a := a) hlam
      (fun x hx => (hb x hx).1) (fun x hx => (hb x hx).2)
    obtain ⟨H, hH⟩ := hess v hv (hsm hs₀) hβ hβ₁
    have ha (j k : Fin (n + 1)) := exists_holderOnWith_fderiv_c2MinimalLinkGraph_inverseMetric
      A hv hK hsub hβ hβ₁.le hH j k
    obtain ⟨D, hD⟩ := exists_holderOnWith_fderiv_c2MinimalLinkGraph_scalarRHS
      A hmin hv hK hsub hβ hβ₁.le hH hgap
    intro p hp
    obtain ⟨R, hR, hRK⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    let r := R / 4
    have hr : 0 < r := by dsimp [r]; positivity
    have h4 : ball p (4 * r) ⊆ K := by rwa [show 4 * r = R by dsimp [r]; ring]
    have h3 : closedBall p (3 * r) ⊆ K := (closedBall_subset_ball (by linarith : 3 * r < 4 * r)).trans h4
    have h2 : ball p (2 * r) ⊆ K := (ball_subset_ball (by linarith : 2 * r ≤ 4 * r)).trans h4
    have hreg := contDiffOn_three_of_elliptic_chart_equation (u := u) (F := F) (a := a) hr hβ hβ₁
      (hu.mono (h4.trans hsub))
      (fun j k x hx => (contDiffAt_c2MinimalLinkGraph_inverseMetric A hv (hsub (h4 hx)) j k).contDiffWithinAt)
      (fun x hx => (contDiffAt_c2MinimalLinkGraph_scalarRHS A hmin hv (hsub (h4 hx)) (hgap x (h4 hx))).contDiffWithinAt)
      (hH.mono h3) (fun j k => ⟨(ha j k).choose, (ha j k).choose_spec.mono h3⟩) ⟨D, hD.mono h3⟩
      (fun x hx => eqn v hv x (h3 hx) (hsm ht₀ x (h3 hx)).1 (hsm ht₀ x (h3 hx)).2)
      (hell.mono_set h2)
    exact (hreg.contDiffAt (ball_mem_nhds p (half_pos hr))).contDiffWithinAt

end Schauder.Analyticity
