import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyChartLinearizedResidual
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyCurvatureDerivativeAt
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderGraphRegularGap
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyHigherComplementaryForcing
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyHigherLinearSolutionLift

/-! # The moving complementary inverse preserves the higher Hölder spaces -/

namespace Schauder.Analyticity

open Filter Set Metric TauCeti.PDE
open scoped NNReal ContDiff Topology

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

open private holderHeightSection_add_smul from Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyCurvatureDerivativeAt

private theorem eventually_norm_add_smul_lt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x u : X) {r : ℝ} (hx : ‖x‖ < r) : ∀ᶠ t : ℝ in 𝓝 0, ‖x + t • u‖ < r := by
  apply (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.norm.eventually_lt
    continuousAt_const
  simpa using hx

attribute [local irreducible] holderHeightDegreeOneL holderCurvatureDegreeOneL
  holderCurvatureComplementL

set_option maxHeartbeats 3200000 in
/-- Uniformly near the reference link, a low-space complementary solution at
a smooth minimal graph belongs to the higher Hölder height space whenever
the complementary datum belongs to the higher Hölder curvature space. -/
theorem AnnularChartCover.exists_holderHeight_complementary_derivative_has_high_regularity
    (C : AnnularChartCover A) (hmin : is_minimal_spherical_link A) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ (W : linkNormalHolderHeightSpace C α), ‖W‖ < r →
      isC2MinimalLinkGraph A (holderHeightSection C W) →
      (∀ i, ContDiffOn ℝ ∞ (fun q => (holderHeightSection C W (A.param i q)).val)
        (A.param i).source) →
      ∀ (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α) {ε : ℝ},
        RepresentsProjectedLinkCurvature C ε M → W ∈ ball 0 ε → DifferentiableAt ℝ M W →
        ∀ (k n : ℕ) (U : (holderHeightDegreeOneL C hα₁.le k).ker)
          (F : linkNormalChartHolderSpace C n α),
        (holderComplementaryCurvatureDerivativeAt C
          (fun θ => by simpa only [dist_zero_right] using Metric.mem_sphere.mp (hmin.2.1 θ.property))
          hα₁.le k M W U).val = linkNormalChartHolderToCurvatureL C hα₁.le n F →
        ∃ V, linkHigherHolderHeightInclusionL C hα₁.le n V = U.val := by
  have hsphere (θ : Γ) : ‖θ.val‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp (hmin.2.1 θ.property)
  obtain ⟨r₁, hr₁, hRegular⟩ := C.exists_holderHeight_regular_gap (α := α) hsphere
  obtain ⟨r₂, hr₂, hUniform⟩ := C.exists_holderHeight_uniformlyElliptic_on_cores (α := α) hsphere
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun W hW hminW hSmooth M ε hGeo hWgeo hM k n U F hSol => ?_⟩
  let v := holderHeightSection C W
  let u := holderHeightSection C U.val
  let O (j : Fin C.count) := ball (C.center j) (C.radius j)
  have hcore (j : Fin C.count) : C.curvatureChartCore j ⊆ (C.heightChartOpens j : Set (Vec l)) :=
    closedBall_subset_ball (by linarith only [(C.good j).1])
  have hsource (j : Fin C.count) : O j ⊆ (A.param (C.index j)).source :=
    (ball_subset_closedBall.trans (hcore j)).trans (ball_subset_closedBall.trans (C.good j).2)
  have hW₁ : ‖W‖ < r₁ := hW.trans_le (min_le_left _ _)
  have hW₂ : ‖W‖ < r₂ := hW.trans_le (min_le_right _ _)
  have hBase := hRegular W hW₁
  have hData (j : Fin C.count) := exists_minimalLinkGraph_chart_smooth_linearized_operator
    A hmin v hminW (C.index j) isOpen_ball (hsource j) ((hSmooth (C.index j)).mono (hsource j))
    (fun p hp => (hBase.2 j ⟨p, ball_subset_closedBall hp⟩).2.2)
  choose a b c D ha hb hc hD heq using hData
  let g (j : Fin C.count) (p : Vec l) :=
    holderCurvatureEvalL C α (A.param (C.index j) p) (fderiv ℝ M W U.val)
  have hForcing (j : Fin C.count) : HasLocalHolderJet α n (O j) (g j) :=
    hasLocalHolderJet_fderiv_of_holderComplementaryCurvatureDerivativeAt C hsphere hα₁.le k n
      M W U F hSol j
  have hG (j : Fin C.count) : HasLocalHolderJet α n (O j) (fun p => D j p (g j p)) := by
    have hD' : HasLocalHolderJet α n (O j) (D j) :=
      HasLocalHolderJet.of_succ ((hD j).of_le (by simp)) isOpen_ball hα₁.le
    have hPair := hD'.prodMk (hForcing j) isOpen_ball
    have hApply : ContDiff ℝ ∞ (fun q : (Vec d →L[ℝ] Vec d) × Vec d => q.1 q.2) :=
      contDiff_fst.clm_apply contDiff_snd
    exact hPair.comp_smooth isOpen_ball hα hα₁.le (fun _ _ => hApply.contDiffAt)
  apply exists_linkHigherHolderHeight_of_linear_chart_equations C hα hα₁ n U.val
    (a := a) (b := b) (c := c) (F := fun j p => D j p (g j p))
    (fun j m n' => HasLocalHolderJet.of_succ (((ha j m n').2).of_le (by simp)) isOpen_ball hα₁.le)
    (fun j => HasLocalHolderJet.of_succ ((hb j).of_le (by simp)) isOpen_ball hα₁.le)
    (fun j => HasLocalHolderJet.of_succ ((hc j).of_le (by simp)) isOpen_ball hα₁.le)
    hG ?_ ?_
  · intro j
    obtain ⟨lam, Λ, hLam, hΛ, hEll⟩ := hUniform W hW₂ j
    refine ⟨lam, Λ, hLam, hΛ, fun p hp => ?_⟩
    have he : (Matrix.of fun m n => a j m n p) =
        (linkChartMetric (linkNormalGraphChart A v (C.index j)) p)⁻¹ :=
      Matrix.ext fun m n => (ha j m n).1 hp
    let Q (G : Matrix (Fin l) (Fin l) ℝ) : Prop :=
      (∀ ξ : Vec l, lam * ‖ξ‖ ^ 2 ≤ G.toQuadraticForm' ξ.ofLp) ∧
        ∀ η ξ : Vec l, |dotProduct η.ofLp (G.mulVec ξ.ofLp)| ≤ Λ * ‖η‖ * ‖ξ‖
    change Q (Matrix.of fun m n => a j m n p)
    have hQ : Q ((linkChartMetric (linkNormalGraphChart A v (C.index j)) p)⁻¹) :=
      hEll (ball_subset_closedBall hp)
    exact he.symm ▸ hQ
  · intro j p hp
    let pj : C.curvatureChartCore j := ⟨p, ball_subset_closedBall hp⟩
    let q : C.heightChartOpens j := ⟨p, hcore j pj.property⟩
    have hU : ContDiffAt ℝ 2 (fun p => (u (A.param (C.index j) p)).val) p :=
      ((U.val.val j).contDiffOn (holderHeightSection_apply C U.val j)).contDiffAt
        ((C.heightChartOpens j).isOpen.mem_nhds q.property)
    let X := linkNormalHolderHeightSpace C α
    have hnear : ∀ᶠ t : ℝ in 𝓝 0, ‖W + t • U.val‖ < r₁ :=
      @eventually_norm_add_smul_lt ↥X (Submodule.normedAddCommGroup X)
        (Submodule.normedSpace X) W U.val r₁ hW₁
    have hAff (t : ℝ) : holderHeightSection C (W + t • U.val) = v + t • u :=
      holderHeightSection_add_smul C W U.val t
    have hGeomNear : ∀ᶠ t : ℝ in 𝓝 0,
        Topology.IsEmbedding (linkDirection (v + t • u)) ∧
        Function.Injective (fderiv ℝ (fun q =>
          (linkNormalGraphChart A (v + t • u) (C.index j) q).val) p) ∧
        ‖(sphericalNormalFiber Γ (A.param (C.index j) p)).starProjection -
          sphericalChartNormalProjection (linkNormalGraphChart A (v + t • u) (C.index j) p).val
            (fderiv ℝ (fun q => (linkNormalGraphChart A (v + t • u) (C.index j) q).val) p)‖ < 1 := by
      filter_upwards [hnear] with t ht
      obtain ⟨hEmbed, hCore⟩ := hRegular (W + t • U.val) ht
      rw [hAff t] at hEmbed hCore
      exact ⟨hEmbed, (hCore j pj).2⟩
    have hDer := hasDerivAt_projectedLinkMeanCurvatureInChart_of_global_fderiv_at
      C M hGeo W U.val hWgeo hM j pj
    have hEval : g j p = (fderiv ℝ M W U.val).val j pj :=
      holderCurvatureEvalL_chart C (fderiv ℝ M W U.val) j pj
    exact heq j u p hp hU hGeomNear (g j p) (hEval.symm ▸ hDer)

end Schauder.Analyticity
