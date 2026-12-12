import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonCovariantChartFrame
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyAnalyticPolarChartFields
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyAnalyticMinimalLinks

/-! # The exact covariant Simon frame of the normalized link family -/

namespace Schauder.Analyticity

open ContinuousLinearMap Metric Set TauCeti TopologicalSpace
open scoped NNReal ContDiff Topology

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 3200000 in
/-- One normalized family of minimal links supplies the actual analytic
covariant Simon frame on every open convex subchart of the finite cover. -/
theorem exists_normalizedMinimalLinkFamily_analyticCovariantChartFrame
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hk : k = l + 1)
    (hmin : is_minimal_spherical_link A) (hα : 0 < α) (hα₁ : α < 1)
    (hint : DegreeOneIntegrable A k) :
    let E := ↥(linkDegreeOneSubspace A k)
    ∃ (V : E → linkNormalHolderHeightSpace C α) (ρ : ℝ),
    let U : Set E := ball 0 ρ
    let v := fun b => holderHeightSection C (V b)
    0 < ρ ∧ v 0 = 0 ∧ HasFDerivAt V (linkDegreeOneHolderInclusion C hsphere k hα₁.le) 0 ∧
    (∀ b ∈ U, holderHeightDegreeOneL C hα₁.le k (V b) = b ∧ isC2MinimalLinkGraph A (v b)) ∧
    ∀ (m n : ℕ) (j : Fin C.count) (Ω : Opens (Vec l)),
      (Ω : Set (Vec l)) ⊆ C.curvatureChartCore j → Convex ℝ (Ω : Set (Vec l)) →
      let J := SimonAreaFirstJet E n d l
      ∃ F : J → Fin (k+n) → CkHolderSpaceOn m α Ω (Vec (d+n)),
        AnalyticOnNhd ℝ F {a : J | a.1 ∈ U} ∧
        ∀ a : J, a.1 ∈ U → ∀ x : Ω, ∀ b : Fin (k+n),
          F a b x = simonSliceEuclideanJetFrame A v hk (C.index j) x
            a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1
            ((fderiv ℝ (fun p => (sphericalNormalFiber Γ (A.param (C.index j) p)).starProjection)
              x.val).flip a.2.2.2.1 + a.2.2.2.2.2) b := by
  intro E
  obtain ⟨V,ρ,_,_,hρ,_,hzero,hderiv,hfamily,_,_,_,_,hDirection,hJoint,_,_,hPolar⟩ :=
    exists_analytic_minimalLinkFamily C hsphere hk hmin hα hα₁ hint
  refine ⟨V,ρ,hρ,hzero,hderiv,fun b hb => ⟨(hfamily b hb).1,(hfamily b hb).2.1⟩,?_⟩
  intro m n j Ω hΩ hconv
  let U : Set E := ball 0 ρ
  let v (b : E) := holderHeightSection C (V b)
  have hCoreSource : C.curvatureChartCore j ⊆ (A.param (C.index j)).source :=
    (closedBall_subset_closedBall (by linarith only [(C.good j).1])).trans (C.good j).2
  have hΩheight : Ω ≤ C.heightChartOpens j :=
    SetLike.coe_subset_coe.mp (hΩ.trans (closedBall_subset_ball (by linarith only [(C.good j).1])))
  have hDirection' := hDirection m j
  rw [Nat.add_comm 2 m] at hDirection'
  obtain ⟨W,hW,hWrep⟩ := hDirection'
  let R : CkHolderSpaceOn ((m+1)+1) α (C.heightChartOpens j) (Vec d) →L[ℝ]
      CkHolderSpaceOn (m+1) α Ω (Vec d) :=
    (CkHolderSpaceOn.inclusionSuccL hconv hα₁.le).comp (CkHolderSpaceOn.restrictL hΩheight)
  let D (b : E) := R (W b)
  have hD : AnalyticOnNhd ℝ D U := fun b hb => (R.analyticAt (W b)).comp (hW b hb)
  have hDrep (b : E) (hb : b ∈ U) (x : Ω) : D b x = linkDirection (v b) (A.param (C.index j) x) := by
    change R (W b) x = _
    simp only [R,ContinuousLinearMap.comp_apply,CkHolderSpaceOn.inclusionSuccL_apply,
      CkHolderSpaceOn.restrictL_apply]
    exact hWrep b hb ⟨x.val,hΩheight x.property⟩
  obtain ⟨J,hJ,hJrep⟩ := hPolar j (m+1)
  obtain ⟨T,hT,hTrep⟩ := exists_analytic_holderPolarTransportField_on_core C j Ω hΩ
    isOpen_ball v (hJoint (C.index j)).2 J hJ hJrep
  have hTrepr (b : E) (hb : b ∈ U) (x : Ω) :
      T b x = linkPolarNormalTransportAt (v b) (A.param (C.index j) x) :=
    hTrep ⟨b,hb⟩ x
  obtain ⟨N,hN⟩ := exists_normalProjectionDeriv_chartField (m := m) hsphere (C.index j)
    (isCompact_closedBall _ _) (convex_closedBall _ _) hCoreSource hΩ hα₁.le
  exact exists_analytic_simonCovariantChartFrame hk (C.index j) hconv hα₁.le
    isOpen_ball v D T hD hT hDrep hTrepr N hN

end Schauder.Analyticity
