import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilySimonChartIdentification
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyAnalyticPolarChartFields

/-! # The two analytic angular fields of the normalized Simon family -/

namespace Schauder.Analyticity

open ContinuousLinearMap Metric Set TauCeti TopologicalSpace
open scoped NNReal ContDiff Topology

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 3000000 in
/-- One normalized family supplies exact local agreement with every
normalized chart, and realizes the direction and polar transport as analytic
higher Hölder fields on every open convex subchart of the finite angular cover. -/
theorem exists_normalizedMinimalLinkFamily_analyticDirectionPolarChartFields_identifying_normalizedCharts
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hk : k = l + 1)
    (hmin : is_minimal_spherical_link A) (hα : 0 < α) (hα₁ : α < 1)
    (hint : DegreeOneIntegrable A k) :
    let E := ↥(linkDegreeOneSubspace A k)
    ∃ (V : E → linkNormalHolderHeightSpace C α) (ρ : ℝ),
    let U : Set E := ball 0 ρ
    let v := fun b => holderHeightSection C (V b)
    0 < ρ ∧ v 0 = 0 ∧ HasFDerivAt V (linkDegreeOneHolderInclusion C hsphere k hα₁.le) 0 ∧
    (∀ b ∈ U, holderHeightDegreeOneL C hα₁.le k (V b) = b ∧ isC2MinimalLinkGraph A (v b)) ∧
    (∀ chart : NormalizedLinkChart A k, ∃ O : Set E, IsOpen O ∧ 0 ∈ O ∧ O ⊆ chart.domain ∧
      O ⊆ U ∧ ∀ b : chart.domain, b.val ∈ O → (chart.height b).val = v b.val) ∧
    ∀ (m : ℕ) (j : Fin C.count) (Ω : Opens (Vec l)),
      (Ω : Set (Vec l)) ⊆ C.curvatureChartCore j → Convex ℝ (Ω : Set (Vec l)) →
      ∃ (D : E → CkHolderSpaceOn (m+1) α Ω (Vec d))
        (T : E → CkHolderSpaceOn (m+1) α Ω (Vec d →L[ℝ] Vec d)),
        AnalyticOnNhd ℝ D U ∧ AnalyticOnNhd ℝ T U ∧
        (∀ b ∈ U, ∀ x : Ω, D b x = linkDirection (v b) (A.param (C.index j) x)) ∧
        ∀ b ∈ U, ∀ x : Ω, T b x = linkPolarNormalTransportAt (v b) (A.param (C.index j) x) := by
  intro E
  obtain ⟨V, ρ, K, η, hρ, hη, hzero, hderiv, hfamily, hK, _, hExhaust, _, hDirection, hJoint, _, _, hPolar⟩ :=
    exists_analytic_minimalLinkFamily C hsphere hk hmin hα hα₁ hint
  refine ⟨V, ρ, hρ, hzero, hderiv, fun b hb => ⟨(hfamily b hb).1, (hfamily b hb).2.1⟩,
    fun chart => chart.exists_open_height_eq_of_exhaustion _
      (fun b hb => (hfamily b hb).2.2.1) K hK hη hExhaust, ?_⟩
  intro m j Ω hΩ hconv
  let U : Set E := ball 0 ρ
  let v (b : E) := holderHeightSection C (V b)
  have hΩheight : Ω ≤ C.heightChartOpens j :=
    SetLike.coe_subset_coe.mp (hΩ.trans (closedBall_subset_ball (by linarith only [(C.good j).1])))
  have hDirection' := hDirection m j
  rw [Nat.add_comm 2 m] at hDirection'
  obtain ⟨W,hW,hWrep⟩ := hDirection'
  let R : CkHolderSpaceOn ((m+1)+1) α (C.heightChartOpens j) (Vec d) →L[ℝ]
      CkHolderSpaceOn (m+1) α Ω (Vec d) :=
    (CkHolderSpaceOn.inclusionSuccL hconv hα₁.le).comp (CkHolderSpaceOn.restrictL hΩheight)
  let D (b : E) := R (W b)
  have hDrep (b : E) (hb : b ∈ U) (x : Ω) :
      D b x = linkDirection (v b) (A.param (C.index j) x) := by
    change R (W b) x = _
    simp only [R,ContinuousLinearMap.comp_apply,CkHolderSpaceOn.inclusionSuccL_apply,
      CkHolderSpaceOn.restrictL_apply]
    exact hWrep b hb ⟨x.val,hΩheight x.property⟩
  obtain ⟨J,hJ,hJrep⟩ := hPolar j (m+1)
  obtain ⟨T,hT,hTrep⟩ := exists_analytic_holderPolarTransportField_on_core C j Ω hΩ
    isOpen_ball v (hJoint (C.index j)).2 J hJ hJrep
  exact ⟨D,T,fun b hb => (R.analyticAt (W b)).comp (hW b hb),hT,hDrep,fun b hb => hTrep ⟨b,hb⟩⟩

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 3000000 in
/-- One normalized family supplies the actual direction and polar transport
as analytic higher Hölder fields on every open convex subchart of the finite
angular cover. -/
theorem exists_normalizedMinimalLinkFamily_analyticDirectionPolarChartFields
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hk : k = l + 1)
    (hmin : is_minimal_spherical_link A) (hα : 0 < α) (hα₁ : α < 1)
    (hint : DegreeOneIntegrable A k) :
    let E := ↥(linkDegreeOneSubspace A k)
    ∃ (V : E → linkNormalHolderHeightSpace C α) (ρ : ℝ),
    let U : Set E := ball 0 ρ
    let v := fun b => holderHeightSection C (V b)
    0 < ρ ∧ v 0 = 0 ∧ HasFDerivAt V (linkDegreeOneHolderInclusion C hsphere k hα₁.le) 0 ∧
    (∀ b ∈ U, holderHeightDegreeOneL C hα₁.le k (V b) = b ∧ isC2MinimalLinkGraph A (v b)) ∧
    ∀ (m : ℕ) (j : Fin C.count) (Ω : Opens (Vec l)),
      (Ω : Set (Vec l)) ⊆ C.curvatureChartCore j → Convex ℝ (Ω : Set (Vec l)) →
      ∃ (D : E → CkHolderSpaceOn (m+1) α Ω (Vec d))
        (T : E → CkHolderSpaceOn (m+1) α Ω (Vec d →L[ℝ] Vec d)),
        AnalyticOnNhd ℝ D U ∧ AnalyticOnNhd ℝ T U ∧
        (∀ b ∈ U, ∀ x : Ω, D b x = linkDirection (v b) (A.param (C.index j) x)) ∧
        ∀ b ∈ U, ∀ x : Ω, T b x = linkPolarNormalTransportAt (v b) (A.param (C.index j) x) := by
  intro E
  obtain ⟨V, ρ, hρ, hzero, hderiv, hfamily, _, hFields⟩ :=
    exists_normalizedMinimalLinkFamily_analyticDirectionPolarChartFields_identifying_normalizedCharts
      C hsphere hk hmin hα hα₁ hint
  exact ⟨V, ρ, hρ, hzero, hderiv, hfamily, hFields⟩

end Schauder.Analyticity
