import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkChartSmoothElliptic
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyMinimalGraphSpatialCoefficients
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilySpatialRegularity

/-! # All-order spatial regularity for small minimal link graphs -/

namespace Schauder.Analyticity

open Metric Set TauCeti.PDE
open scoped ContDiff NNReal

noncomputable section


set_option maxHeartbeats 1500000 in
/-- A fixed first-jet threshold gives local smoothness for every geometric
minimal competitor on a compact subchart. The threshold is chosen once
for the scalar equation and its ellipticity, uniformly in the derivative order. -/
theorem exists_c2MinimalLinkGraph_contDiffOn_infty
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (hmin : is_minimal_spherical_link A)
    (i : Fin A.count) {K : Set (Vec l)} (hK : IsCompact K) (hsub : K ⊆ (A.param i).source) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : NormalSection Γ, isC2MinimalLinkGraph A v →
      let u := fun x => (v (A.param i x)).val
      (∀ x ∈ K, ‖u x‖ < δ ∧ ‖fderiv ℝ u x‖ < δ) → ContDiffOn ℝ ∞ u (interior K) := by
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
    let J (p : Vec (n + 1)) := (p, u p, fderiv ℝ u p)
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
    have hgap (x : Vec (n + 1)) (hx : x ∈ K) :=
      gap v x hx (hd x hx) (hsm hg₀ x hx).1 (hsm hg₀ x hx).2
    have hb (x : Vec (n + 1)) (hx : x ∈ K) :=
      ell v x hx (hd x hx) (hsm he₀ x hx).1 (hsm he₀ x hx).2
    obtain ⟨H, hH⟩ := hess v hv (hsm hs₀) hβ hβ₁
    have huβ : HasLocalHolderJet β 2 (interior K) u :=
      ⟨hu.mono (interior_subset.trans hsub), fun _ h _ => ⟨H, hH.mono (h.trans interior_subset)⟩⟩
    obtain ⟨a, F, ha, hFE, hFS⟩ := exists_c2MinimalLinkGraph_chart_smooth_firstJet_data A hmin hv i
    have haEq (j k : Fin (n + 1)) (p : Vec (n + 1)) (hp : p ∈ K) :
        a j k (J p) = (linkChartMetric (linkNormalGraphChart A v i) p)⁻¹ j k :=
      (ha j k p (hsub hp)).1
    have heq (p : Vec (n + 1)) (hp : p ∈ interior K) :
        ∑ j, ∑ k, a j k (J p) • chartPartial j (chartPartial k u) p = F (J p) := by
      have hpK : p ∈ K := interior_subset hp
      calc
        _ = ∑ j, ∑ k, (linkChartMetric (linkNormalGraphChart A v i) p)⁻¹ j k •
              chartPartial j (chartPartial k u) p := by simp only [haEq _ _ _ hpK]
        _ = c2MinimalLinkGraphChartRHS A v i p :=
          eqn v hv p hpK (hsm ht₀ p hpK).1 (hsm ht₀ p hpK).2
        _ = F (J p) := (hFE p (hsub hpK)).symm
    have hell := uniformlyEllipticOn_chartMatrix (a := fun j k p => a j k (J p))
      (S := interior K) (Λ := Λ) hlam (by
        intro p hp ξ
        have hpK : p ∈ K := interior_subset hp
        change lam * ‖ξ‖ ^ 2 ≤ ∑ j, ∑ k, ξ j * a j k (J p) * ξ k
        simpa only [haEq _ _ _ hpK] using (hb p hpK).1 ξ) (by
        intro p hp j k
        have hpK : p ∈ K := interior_subset hp
        change |a j k (J p)| ≤ Λ
        simpa only [haEq _ _ _ hpK] using (hb p hpK).2 j k)
    exact contDiffOn_infty_of_quasilinear_chart_equation isOpen_interior hβ hβ₁ huβ
      (a := a) (F := F)
      (fun j k p hp => (ha j k p (hsub (interior_subset hp))).2)
      (fun p hp => hFS p (hsub (interior_subset hp)) (hgap p (interior_subset hp))) heq hell

/-- A single Hölder-height threshold gives spatial smoothness of both
the physical normal section and its spherical graph in every atlas chart. -/
theorem exists_holderHeightSection_contDiffOn_infty
    {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}
    (C : AnnularChartCover A) (hmin : is_minimal_spherical_link A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ W : linkNormalHolderHeightSpace C α,
      ‖W‖ < ε → isC2MinimalLinkGraph A (holderHeightSection C W) →
      ∀ i, ContDiffOn ℝ ∞ (fun q => (holderHeightSection C W (A.param i q)).val) (A.param i).source ∧
        ContDiffOn ℝ ∞ (fun q => (linkNormalGraphChart A (holderHeightSection C W) i q).val)
          (A.param i).source := by
  have hchoice (j : Fin C.count) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ v : NormalSection Γ, isC2MinimalLinkGraph A v →
        let u := fun p => (v (A.param (C.index j) p)).val
        (∀ p ∈ closedBall (C.center j) (C.radius j), ‖u p‖ < δ ∧ ‖fderiv ℝ u p‖ < δ) →
        ContDiffOn ℝ ∞ u (ball (C.center j) (C.radius j)) := by
    let K := closedBall (C.center j) (C.radius j)
    have hsub : K ⊆ (A.param (C.index j)).source :=
      (closedBall_subset_closedBall (by linarith only [(C.good j).1])).trans (C.good j).2
    obtain ⟨δ, hδ, h⟩ := exists_c2MinimalLinkGraph_contDiffOn_infty A hmin (C.index j)
      (isCompact_closedBall _ _) hsub
    exact ⟨δ, hδ, fun v hv hsmall => (h v hv hsmall).mono (interior_maximal ball_subset_closedBall isOpen_ball)⟩
  choose δ hδ h using hchoice
  obtain ⟨ε, hε, hεδ⟩ := Pi.exists_forall_pos_add_lt (x := fun _ => (0 : ℝ)) hδ
  refine ⟨ε, hε, fun W hW hv i => ?_⟩
  have hcore (j : Fin C.count) := h j _ hv (by
    intro p hp
    have hp' : p ∈ (C.heightChartOpens j : Set (Vec l)) :=
      closedBall_subset_ball (by linarith only [(C.good j).1]) hp
    have hjet := norm_firstJet_holderHeightSection_le C W j ⟨p, hp'⟩
    have hlt : ‖W‖ < δ j := hW.trans (by simpa using hεδ j)
    exact ⟨hjet.1.trans_lt hlt, hjet.2.trans_lt hlt⟩)
  have hall (m : ℕ) := C.contDiffOn_height_and_graphChart_of_cover hv.2.1 m
    (fun j => (contDiffOn_infty.mp (hcore j)) m) i
  exact ⟨contDiffOn_infty.mpr fun m => (hall m).1, contDiffOn_infty.mpr fun m => (hall m).2⟩

/-- The normalized Hölder family has smooth heights and embedded graph charts
on one parameter ball, with the ball independent of the derivative order. -/
theorem ExhaustsC2SmallMinimalLinkGraphs.exists_ball_contDiffOn_infty
    {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}
    (C : AnnularChartCover A) (hmin : is_minimal_spherical_link A) {k : ℕ}
    {V : ↥(linkDegreeOneSubspace A k) → ↥(linkNormalHolderHeightSpace C α)}
    (hV : ExhaustsC2SmallMinimalLinkGraphs C V) (hzero : V 0 = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ AnalyticOnNhd ℝ V (ball 0 ρ) ∧
      ∀ b ∈ ball 0 ρ, isC2MinimalLinkGraph A (holderHeightSection C (V b)) ∧
        ∀ i, ContDiffOn ℝ ∞ (fun q => (holderHeightSection C (V b) (A.param i q)).val)
          (A.param i).source ∧
           ContDiffOn ℝ ∞ (fun q => (linkNormalGraphChart A (holderHeightSection C (V b)) i q).val)
             (A.param i).source := by
  let P (W : linkNormalHolderHeightSpace C α) := isC2MinimalLinkGraph A (holderHeightSection C W)
  let Q (W : linkNormalHolderHeightSpace C α) := ∀ i,
    ContDiffOn ℝ ∞ (fun q => (holderHeightSection C W (A.param i q)).val) (A.param i).source ∧
    ContDiffOn ℝ ∞ (fun q => (linkNormalGraphChart A (holderHeightSection C W) i q).val) (A.param i).source
  have data := hV.choose_spec.choose_spec.choose_spec
  have reg := exists_holderHeightSection_contDiffOn_infty (α := α) C hmin
  exact exists_analytic_ball_of_regularity_near_zero V P Q hzero data.1 data.2.2.1 data.2.2.2.1 reg

end

end Schauder.Analyticity
