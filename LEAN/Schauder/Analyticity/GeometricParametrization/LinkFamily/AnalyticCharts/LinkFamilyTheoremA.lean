import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyAnalyticChartJets
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyAnalyticMinimalLinks
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyConeVertex
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderAngularLimit
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyNormalizedChartConstruction
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyNormalizedChartDerivative
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyUniformHeightLimit

/-! # The normalized analytic link chart used in Theorem A -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff NNReal Topology

noncomputable section

variable {d l k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

private theorem eventually_isolatedConeVertex_of_linkFamily
    (A : LinkAtlas l Γ) (hl : 0 < l) (hc : is_minimal_cone_link A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ)
    (hv0 : v 0 = 0) (hcont : ∀ θ, ContinuousAt (fun b => (v b θ).val) 0) :
    ∀ᶠ b in 𝓝 0, (∃ B : LinkAtlas l (range (linkDirection (v b))), is_minimal_spherical_link B) →
      has_isolated_cone_vertex l (range (linkDirection (v b))) := by
  obtain ⟨q, δ, hδ, hsample⟩ := exists_independent_link_sample_of_small_perturbation A hl hc hsphere
  have hDir (θ : Γ) : ContinuousAt (fun b => linkDirection (v b) θ) 0 := by
    have h : ContinuousAt (fun b => θ.val + (v b θ).val) 0 :=
      continuousAt_const.add (hcont θ)
    have hn : ‖θ.val + (v 0 θ).val‖ ≠ 0 := by simp [hv0, hsphere θ]
    exact (h.norm.inv₀ hn).smul h
  have hDir0 (θ : Γ) : linkDirection (v 0) θ = θ.val := by simp [linkDirection, hv0, hsphere θ]
  have hNear (i : Fin (l + 2)) : ∀ᶠ b in 𝓝 0, dist (linkDirection (v b) (q i)) (q i).val < δ := by
    have he := (hDir (q i)).preimage_mem_nhds (ball_mem_nhds _ hδ)
    rw [hDir0] at he
    exact he
  filter_upwards [eventually_all.mpr hNear] with b hb hAtlas
  obtain ⟨B, hB⟩ := hAtlas
  let f (i : Fin (l + 2)) : range (linkDirection (v b)) :=
    ⟨linkDirection (v b) (q i), mem_range_self _⟩
  exact has_isolated_cone_vertex_of_independent_link_sample B
    (fun θ => mem_sphere_zero_iff_norm.mp (hB.2.1 θ.property)) f (hsample _ hb)

private theorem locallyExhaustsMinimalLinks_of_smaller_ball
    (C : AnnularChartCover A) (hα : α ≤ 1) (chart : NormalizedLinkChart A k)
    (V : ↥(linkDegreeOneSubspace A k) → linkNormalHolderHeightSpace C α)
    {ρ r η : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) (hη : 0 < η)
    (hDom : chart.domain = ball 0 r)
    (hHeight : ∀ b : chart.domain, (chart.height b).val = holderHeightSection C (V b.val))
    (hNorm : ∀ b ∈ ball 0 ρ, holderHeightDegreeOneL C hα k (V b) = b)
    (K : Fin A.count → Set (Vec l))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (A.param i).source)
    (hCover : ∀ θ : Γ, ∃ i, θ ∈ (A.param i) '' interior (K i))
    (hExhaust : ∀ w : NormalSection Γ, isC2MinimalLinkGraph A w →
      (∀ i m, m ≤ 2 → ∀ p ∈ K i,
        ‖iteratedFDeriv ℝ m (fun q => (w (A.param i q)).val) p‖ < η) →
      ∃! b : ball (0 : ↥(linkDegreeOneSubspace A k)) ρ, holderHeightSection C (V b.val) = w) :
    locallyExhaustsMinimalLinks chart := by
  obtain ⟨D, hD, hBound⟩ := exists_norm_holderCurvatureJetL_le_of_uniform_bound (α := α) C
  let η' := min η (r / (D + 1))
  have hη' : 0 < η' := lt_min hη (div_pos hr (by positivity))
  refine ⟨K, η', hη', hK, hCover, ?_⟩
  intro w hw hClose
  obtain ⟨b, hb, hUnique⟩ := hExhaust w hw (fun i m hm p hp =>
    (hClose i m hm p hp).trans_le (min_le_left _ _))
  let U := holderHeightToCurvatureL C hα (V b.val)
  have hField (θ : Γ) : ‖holderCurvatureEvalL C α θ U‖ ≤ η' := by
    change ‖holderCurvatureEvalL C α θ (holderHeightToCurvatureL C hα (V b.val))‖ ≤ η'
    rw [holderCurvatureEvalL_heightToCurvature_eq_holderHeightSection, hb]
    obtain ⟨i, p, hp, rfl⟩ := hCover θ
    simpa only [norm_iteratedFDeriv_zero] using (hClose i 0 (by omega) p (interior_subset hp)).le
  have hParam : ‖b.val‖ ≤ D * η' := by
    rw [← hNorm b.val b.property]
    exact ((linkDegreeOneSubspace A k).norm_orthogonalProjectionOnto_apply_le
      (holderCurvatureJetL C α U)).trans (hBound U hη'.le hField)
  have hSmall : D * η' < r := by
    have hx : D * (r / (D + 1)) < r := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < D + 1)]
      nlinarith only [hr]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hD).trans_lt hx
  have hb' : b.val ∈ chart.domain := by
    rw [hDom, mem_ball, dist_zero_right]
    exact hParam.trans_lt hSmall
  let b' : chart.domain := ⟨b.val, hb'⟩
  refine ⟨b', (hHeight b').trans hb, ?_⟩
  intro c hc
  have hc' : c.val ∈ ball (0 : ↥(linkDegreeOneSubspace A k)) ρ := by
    apply ball_subset_ball hrρ
    exact (congrArg (fun U : Set ↥(linkDegreeOneSubspace A k) => c.val ∈ U) hDom).mp c.property
  have he := hUnique ⟨c.val, hc'⟩ ((hHeight c).symm.trans hc)
  exact Subtype.ext (congrArg (fun x : ball (0 : ↥(linkDegreeOneSubspace A k)) ρ => x.val) he)

set_option maxHeartbeats 1800000 in
/-- Under the model hypotheses of Theorem A, Lemma 3.1 gives a normalized
analytic parameter chart with the angular L² derivative and C² exhaustion
required by the theorem statement. -/
theorem exists_analyticNormalizedLinkChart (A : LinkAtlas l Γ) (hk : k = l + 1)
    (hl : 0 < l) (hc : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k) :
    ∃ chart : NormalizedLinkChart A k, IsAnalyticLinkFamily chart := by
  let α : ℝ≥0 := 1 / 2
  have hα : 0 < α := by norm_num [α]
  have hα₁ : α < 1 := by norm_num [α]
  let C := annularChartCover A
  have hsphere (θ : Γ) : ‖θ.val‖ = 1 := mem_sphere_zero_iff_norm.mp (hc.1.2.1 θ.property)
  obtain ⟨V, ρ, K, η, hρ, hη, hv0, hVd, hFamily, hK, hCover, hExhaust, hHigher,
    _⟩ := exists_analytic_minimalLinkFamily C hsphere hk hc.1 hα hα₁ hint
  let E := ↥(linkDegreeOneSubspace A k)
  let v (b : E) := holderHeightSection C (V b)
  have hEval (θ : Γ) : ContinuousAt (fun b => (v b θ).val) 0 := by
    let L := (holderCurvatureEvalL C α θ).comp (holderHeightToCurvatureL C hα₁.le)
    have he : (fun b => (v b θ).val) = L ∘ V := by
      funext b
      exact (holderCurvatureEvalL_heightToCurvature_eq_holderHeightSection C hα₁.le (V b) θ).symm
    rw [he]
    exact L.continuous.continuousAt.comp hVd.continuousAt
  have hv := eventually_isolatedConeVertex_of_linkFamily A hl hc hsphere v hv0 hEval
  obtain ⟨r₀, hr₀, hrBall⟩ := Metric.mem_nhds_iff.mp hv
  let r := min ρ r₀
  have hr : 0 < r := lt_min hρ hr₀
  have hSub : ball (0 : E) r ⊆ ball 0 ρ := ball_subset_ball (min_le_left _ _)
  have hFamily' (b : E) (hb : b ∈ ball 0 r) := (hFamily b (hSub hb)).2
  have hVertex (b : E) (hb : b ∈ ball 0 r) : has_isolated_cone_vertex l (range (linkDirection (v b))) :=
    hrBall (ball_subset_ball (min_le_right _ _) hb) (hFamily' b hb).2.2
  choose W hW hRep using hHigher
  have hJoint (i : Fin A.count) := contDiffOn_holderHeightSection_joint C hα₁.le
    (show IsOpen (ball (0 : E) ρ) from isOpen_ball) V W hW hRep i
  obtain ⟨chart, hDom, hHeight⟩ := exists_normalizedLinkChart_of_local_family (ball (0 : E) r) v
    isOpen_ball (mem_ball_self hr) hv0 hl hFamily' hVertex
    (fun i => (hJoint i).mono (prod_mono hSub (subset_refl _)))
  refine ⟨chart, ?_, hasNormalizedLinkDerivative_of_holderHeight C hsphere hα₁.le chart V hVd hHeight, ?_⟩
  · apply analyticLinkJets_of_higherHolder C hα₁.le chart V hHeight
    intro n
    have hSub' : chart.domain ⊆ ball (0 : E) ρ := by rw [hDom]; exact hSub
    exact ⟨W n, (hW n).mono hSub', fun b hb => hRep n b (hSub' hb)⟩
  · exact locallyExhaustsMinimalLinks_of_smaller_ball C hα₁.le chart V hr (min_le_left _ _) hη
      hDom hHeight (fun b hb => (hFamily b hb).1) K hK hCover hExhaust

end

end Schauder.Analyticity
