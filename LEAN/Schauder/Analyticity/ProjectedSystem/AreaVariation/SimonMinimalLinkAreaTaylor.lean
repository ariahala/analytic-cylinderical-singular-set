import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilySimonChartIdentification
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonCovariantAreaTaylor

/-! # Area Taylor estimates for the normalized family of minimal links -/

namespace Schauder.Analyticity

open Set Metric
open scoped NNReal ContDiff Topology

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

/-- The nonlinear part of the first derivative of a scalar density has a
two-point increment bounded by jet size times jet distance. -/
def HasQuadraticAreaCovectorRemainder {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : X → ℝ) : Prop :=
  let J := fderiv ℝ e
  let R := fun a => J a - J 0 - fderiv ℝ J 0 a
  ∃ K : ℝ, 0 ≤ K ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ a b : X,
    ‖a‖ < δ → ‖b‖ < δ → ‖R a - R b‖ ≤ K * max ‖a‖ ‖b‖ * ‖a-b‖

set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 2400000 in
set_option cleanup.letToHave false in
/-- The normalized minimal-link family can be chosen so that the covariant
area density is analytic in all its independent jets, with a quadratic
increment bound on each angular chart core at each fixed point. The
constant and jet radius can depend on the angular point and the spine
dimension. The link family is common to all of them. -/
theorem exists_normalizedMinimalLinkFamily_areaCovectorTaylor
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {k : ℕ} (hk : k = l+1)
    (hmin : is_minimal_spherical_link A) (hα : 0 < α) (hα₁ : α < 1) (hint : DegreeOneIntegrable A k) :
    let E := ↥(linkDegreeOneSubspace A k)
    ∃ (ρ : ℝ) (V : E → linkNormalHolderHeightSpace C α), 0 < ρ ∧ V 0 = 0 ∧
      HasFDerivAt V (linkDegreeOneHolderInclusion C hsphere k hα₁.le) 0 ∧
      (∀ b, holderHeightDegreeOneL C hα₁.le k (V b) = b) ∧
      (∀ b ∈ ball 0 ρ, isC2MinimalLinkGraph A (holderHeightSection C (V b))) ∧
      (∀ chart : NormalizedLinkChart A k, ∃ O : Set E, IsOpen O ∧ 0 ∈ O ∧ O ⊆ chart.domain ∧
        O ⊆ ball 0 ρ ∧ ∀ b : chart.domain, b.val ∈ O → (chart.height b).val = holderHeightSection C (V b.val)) ∧
      ∀ (n : ℕ) (j : Fin C.count) (x : C.curvatureChartCore j),
        let e := simonCovariantAreaFirstJetDensity (n := n) A (fun b => holderHeightSection C (V b)) hk (C.index j) x.val
        AnalyticAt ℝ e 0 ∧ HasQuadraticAreaCovectorRemainder e := by
  intro E
  obtain ⟨V, ρ, K, η, hρ, hη, hV0, hVd, hNorm, hFamily, hHigher, hK, _, hExhaust⟩ :=
    exists_normalized_minimalLinkFamily_analytic_higher C hsphere hk hmin hα hα₁ hint
  let U := ball (0 : E) ρ
  let v (b : E) := holderHeightSection C (V b)
  let height (b : U) : SmoothNormalSection A :=
    ⟨v b.val, fun i m => ((hFamily b.val b.property).2.1 i).1.of_le (by simp)⟩
  have hzero : v 0 = 0 := by
    change holderHeightSection C (V 0) = 0
    rw [hV0]
    apply holderHeightSection_eq_of_represents
    intro j q
    change (0 : Vec d) = (0 : LinkHolderChartHeights C α) j q
    simp
  have hParam (b : E) (hb : b ∈ U) : ∃ w : SmoothNormalSection A, w.val = v b ∧ normalizedLinkParameter A k w b := by
    let w := height ⟨b,hb⟩
    refine ⟨w,rfl,?_⟩
    exact (normalizedLinkParameter_iff_holderHeightDegreeOneL C hsphere hα₁.le (V b) w
      (holderHeightSection_apply C (V b)) b).mpr (hNorm b)
  refine ⟨ρ, V, hρ, hV0, hVd, hNorm, fun b hb => (hFamily b hb).1,
    fun chart => chart.exists_open_height_eq_of_exhaustion v hParam K hK hη hExhaust, ?_⟩
  intro n j x e
  have hsrc : C.curvatureChartCore j ⊆ (A.param (C.index j)).source :=
    (closedBall_subset_closedBall (by linarith only [(C.good j).1])).trans (C.good j).2
  have hHeight : analyticNormalSectionJetsOnChart A U height (C.index j) (C.curvatureChartCore j) := by
    intro m
    obtain ⟨W,hW,hRep⟩ := hHigher m
    obtain ⟨F,hF,hval⟩ := exists_analytic_heightJets_on_fixed_chart C hα₁.le V
      (n := m) (m := m) (by omega) W hW hRep j (K := C.curvatureChartCore j)
      (closedBall_subset_ball (by linarith only [(C.good j).1]))
    exact ⟨F,hF,fun b p => hval b.val b.property p⟩
  have hT := analyticNormalSectionPolarTransportJetsOnChart_of_heightJets U height (C.index j)
    (isCompact_closedBall _ _) hsrc hHeight (fun b => (hFamily b.val b.property).1) hsphere
    (fun b θ => (hFamily b.val b.property).2.2 θ)
  have h₀ : (0 : E) ∈ U := mem_ball_self hρ
  exact ⟨analyticAt_simonCovariantAreaFirstJetDensity_zero hsphere isOpen_ball h₀ height v (fun _ => rfl) hzero
      n hk (C.index j) (isCompact_closedBall _ _) hsrc hHeight hT x.property,
    exists_covariantAreaCovector_taylorIncrement_bound hsphere isOpen_ball h₀ height v (fun _ => rfl) hzero
      n hk (C.index j) (isCompact_closedBall _ _) hsrc hHeight hT x.property⟩

end Schauder.Analyticity
