import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonWitnessNormalizedSlice
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.NormalizedAngularSobolevRealization

/-! # Angular comparison with the frozen tangent slice at the unit base point -/

namespace Schauder.Analyticity

open Set Metric
open scoped ContDiff

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option cleanup.letToHave false in
/-- At every physical rescaling radius the normalized witness displacement at
`(1,0)` differs from the fixed tangent profile at the same spine point by
`O(ε * ρ ^ σ)` in every finite angular chart derivative and angular Sobolev norm.
The cover and comparison constants are uniform over the Simon data. -/
theorem SimonData.exists_angularSliceComparison
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bound : ℕ → ℝ → ℝ) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
      ∃ (D : AnnularChartCover A) (Ca Cs : ℕ → ℝ), (∀ m, 0 ≤ Ca m ∧ 0 ≤ Cs m) ∧
      ∃ R > 0, ∃ ε₀ > 0,
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 ≤ σ → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bound →
        SimonLinkFamilyAgreement chart U v b τ ∧ ∀ y ∈ ball 0 τ,
        let L := fderiv ℝ Φ y
        let θ := linkDirection (chart.height (b y)).val
        let Θ := fun q : B × Γ => linkDirection (v q.1) q.2
        let T := fun q : B × Γ => linkPolarNormalTransportAt (v q.1) q.2
        ∃ (qK : PhysicalAngularSlice Γ B) (χ : SmoothNormalSection A),
          (qK.center, qK.label) ∈ ball 0 R ∧
          qK.IsNormalized A hsphere k Θ T (tangentHorizontalHeight L θ) 1 (0 : Vec n) ∧
          (∀ ξ, (qK.horizontalRadius ξ,qK.horizontalAngle ξ,qK.normal ξ) ∈
            ball (unitAnnulusPhysicalModel (1,ξ,(0 : Vec n))) (1/8)) ∧
          (fun ξ => (χ.val ξ).val) = ⇑qK.normal ∧
          ∀ ρ : ℝ, 0 < ρ → ρ < τ/16 → ∃ h : UnitAnnulusPhysicalBase Γ n → Vec d,
            IsHorizontalSimonPatch A θ L (Φ y,y) (splitCoords d n '' (weight M).support)
              (splitCoords d n '' regularSet (k+n) (weight M).support)
              ρ (bound 2 (1/2) * ε * ρ ^ σ) h ∧
            ∃ (q : PhysicalAngularSlice Γ B) (u : SmoothNormalSection A),
              (q.center, q.label) ∈ ball 0 R ∧ q.IsNormalized A hsphere k Θ T h 1 (0 : Vec n) ∧
              (∀ ξ, (q.horizontalRadius ξ,q.horizontalAngle ξ,q.normal ξ) ∈
                ball (unitAnnulusPhysicalModel (1,ξ,(0 : Vec n))) (1/8) ∧
                (Φ y,y) + ρ • unitAnnulusHorizontalGraph h (q.horizontalRadius ξ,q.horizontalAngle ξ,0) ∈
                  splitCoords d n '' (weight M).support) ∧
              (fun ξ => (u.val ξ).val) = ⇑q.normal ∧
              UnitSliceAngularJetComparison D qK.normal q.normal Ca (ε * ρ ^ σ) ∧
              ∀ m, ‖smoothLinkSobolev A hsphere m u - smoothLinkSobolev A hsphere m χ‖ ≤
                Cs m * (ε * ρ ^ σ) := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  have hunit : ((1, 0) : Point n) ∈ unitAnnulusNormalizedBase n :=
    ⟨⟨by norm_num, by norm_num⟩, mem_ball_self (by norm_num)⟩
  obtain ⟨U,v,hU,h0,hv,D,Ca,hCa,R,η,hR,_,hη,Cg,Ch,_,ε₀,hε₀,hData⟩ :=
    SimonData.exists_normalizedTangentSliceComparison_with_angularJets chart n hsphere hk hl hcone hint K hK bound
  obtain ⟨Cs,hCs,hSob⟩ :=
    D.exists_smoothLinkSobolev_sub_le_of_chart_derivative_bounds hsphere Ca hCa
  refine ⟨U,v,hU,h0,hv,D,Ca,Cs,fun m => ⟨hCa m,hCs m⟩,R,hR,ε₀,hε₀,?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hSimon
  obtain ⟨hAgree,hAnnulus⟩ := hData σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hSimon
  refine ⟨hAgree,?_⟩
  intro y hy
  obtain ⟨_,_,gRef,_,vRef,_,⟨⟨_,_,_,_,hGeomRef,_⟩,_,qK,hgRef,hvRef,hqK,hNear,_⟩,hJetRef,_⟩ :=
    hAnnulus y hy (τ/32) (by positivity) (by linarith only [hτ])
  have hTrial : (qK.center,qK.label) ∈ ball 0 R := by
    rw [hgRef]
    exact (hGeomRef (1,0) hunit).1
  obtain ⟨χ,hχ⟩ := D.exists_realizedSmoothNormalSection qK.normal
    (fun ξ => (hqK.1 ξ).2.1) (fun j p hp => by rw [hvRef]; exact (hJetRef j p hp).1)
  refine ⟨qK,χ,hTrial,hqK,fun ξ => ball_subset_ball hη (hNear ξ),hχ,?_⟩
  intro ρ hρ hρτ
  obtain ⟨h,hPatch,g₀,g₁,v₀,v₁,⟨⟨_,_,_,_,hGeom,_⟩,_,_,_,_,_,_,hUnique⟩,hJets,q,hqg,hqv,hq,hqNear⟩ :=
    hAnnulus y hy ρ hρ hρτ
  obtain ⟨_,hFrozen,_⟩ := hUnique qK hTrial hqK hNear
  have hg₁ := (hGeom (1,0) hunit).2.1
  have hTrial₁ : (q.center,q.label) ∈ ball 0 R := by
    rw [hqg]
    exact hg₁
  have hJets' : UnitSliceAngularJetComparison D qK.normal q.normal Ca (ε * ρ ^ σ) := by
    rw [hFrozen,hqv]
    exact hJets
  obtain ⟨χ',u,hχ',hu,hEstimate⟩ := hSob qK.normal q.normal (ε * ρ ^ σ)
    (mul_nonneg hε (Real.rpow_nonneg hρ.le _)) (fun ξ => ⟨(hqK.1 ξ).2.1,(hq.1 ξ).2.1⟩)
    (fun j p hp => ⟨(hJets' j p hp).1,(hJets' j p hp).2.1⟩) (fun j p hp => (hJets' j p hp).2.2)
  have hχeq : χ' = χ := by
    apply Subtype.ext
    funext ξ
    exact Subtype.ext (congrFun (hχ'.trans hχ.symm) ξ)
  subst χ'
  refine ⟨h,hPatch,q,u,hTrial₁,hq,?_,hu,hJets',hEstimate⟩
  intro ξ
  have hNear' := ball_subset_ball hη (hqNear ξ)
  refine ⟨hNear',?_⟩
  have hDist := mem_ball.mp hNear'
  rw [Prod.dist_eq,max_lt_iff] at hDist
  have hr : dist (q.horizontalRadius ξ) 1 < 1/8 := hDist.1
  rw [Real.dist_eq,abs_lt] at hr
  apply (hPatch.2.1 _ ?_).1
  exact ⟨⟨by linarith only [hr.1],by linarith only [hr.2]⟩,by simp⟩

end Schauder.Analyticity
