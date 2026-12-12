import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceFixedModelGaugeMargins
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceFrozenTangentPair
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeNormalizedComparison
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeAngularOrdinaryJets
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonFrozenTangentParameterJets

/-! # Quantitative comparison of the normalized unit slices of tilted cylinders -/

namespace Schauder.Analyticity

open Metric Set

variable {l d n k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option cleanup.letToHave false in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 3800000 in
/-- A common finite atlas and common trial and root neighborhoods apply to
every pair of small tangents. The difference of their solved unit slices,
including every angular derivative of the normal, is bounded linearly by
the difference of the two tilt and link parameters. -/
theorem SimonFixedTrialModelGeometry.exists_frozenTangentGaugePairComparison
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A)
    {U : Set ↥(linkDegreeOneSubspace A k)} {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}
    (hU : IsOpen U) (h0 : 0 ∈ U) (hv : v 0 = 0)
    {D : AnnularChartCover A} {parent : Fin D.count → Fin (annularChartCover A).count}
    (hidx : ∀ j, D.index j = (annularChartCover A).index (parent j))
    (hgeom : SimonFixedTrialModelGeometry (annularChartCover A) hsphere k n U v D parent)
    {Rmax ηmax : ℝ} (hRmax : 0 < Rmax) (hηmax : 0 < ηmax) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let B := ↥(linkDegreeOneSubspace A k)
    let X := (Vec n →L[ℝ] Vec d) × B
    ∃ R η r : ℝ, 0 < R ∧ R ≤ Rmax ∧ 0 < η ∧ η ≤ ηmax ∧ 0 < r ∧
      ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∃ K : ℕ → ℝ, (∀ m, 0 ≤ K m) ∧
      ∀ t ∈ closedBall (0 : X) r, ∀ t' ∈ closedBall (0 : X) r,
        ∃ q q' : PhysicalAngularSlice Γ B, q.IsSmallTangentGauge hsphere v t R η ∧
          q'.IsSmallTangentGauge hsphere v t' R η ∧
          (∀ p : PhysicalAngularSlice Γ B, p.IsSmallTangentGauge hsphere v t R η →
            (p.center,p.label) = (q.center,q.label) ∧ p.normal = q.normal) ∧
          ‖(q'.center,q'.label)-(q.center,q.label)‖ ≤ K₀ * ‖t'-t‖ ∧
          UnitSliceAngularJetComparison D q.normal q'.normal K ‖t'-t‖ := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let B := ↥(linkDegreeOneSubspace A k)
  let X := (Vec n →L[ℝ] Vec d) × B
  let _ : FiniteDimensional ℝ B := finiteDimensional_linkDegreeOneSubspace A hsphere k
  let _ : ProperSpace B := FiniteDimensional.proper ℝ B
  let C := annularChartCover A
  let Θ := fun q : B × Γ => linkDirection (v q.1) q.2
  let T := fun q : B × Γ => linkPolarNormalTransportAt (v q.1) q.2
  let G := fun j : Fin D.count => witnessHorizontalDomain (n := n) C (parent j)
  let height (t : X) := tangentHorizontalHeight t.1 (linkDirection (v t.2))
  have hmodel (θ : Γ) : Θ (0,θ) = θ.val ∧ T (0,θ) = 1 := by
    change linkDirection (v 0) θ = θ.val ∧ linkPolarNormalTransportAt (v 0) θ = 1
    rw [hv]
    exact ⟨by simp [linkDirection,hsphere θ],linkPolarNormalTransportAt_zero hsphere θ⟩
  obtain ⟨H,hH,hraw⟩ := C.exists_small_tangentHorizontalHeight_parameter_jet_bounds
    n hsphere hU h0 v hv hgeom.2.1
  obtain ⟨P⟩ := nonempty_unitAnnulusPhysicalComparisonAtlas D hsphere Θ T hU h0
    (fun j => hgeom.2.1 (D.index j)) (fun j => hgeom.2.2.1 (D.index j)) hmodel G
    (fun j => isOpen_witnessHorizontalDomain C (parent j)) hgeom.1 H hH
  obtain ⟨R,η,s,hR,hRcap,hη,hηcap,hη₁,hs,hsP,hdata⟩ :=
    hgeom.exists_cappedPhysicalGaugeComparisonData hsphere hk hl hcone hU h0 hv
      (lt_min hRmax (half_pos P.threshold_pos)) (lt_min hηmax (half_pos P.tolerance_pos)) P.threshold_pos
  obtain ⟨r₀,hr₀,_,hparam⟩ := hraw s hs
  let r := min r₀ (min (R/2) (1/2))
  have hr : 0 < r := lt_min hr₀ (lt_min (half_pos hR) (by norm_num))
  have hsub : closedBall (0 : X) r ⊆ closedBall 0 r₀ := closedBall_subset_closedBall (min_le_left ..)
  have hhalf : r ≤ 1/2 := (min_le_right ..).trans (min_le_right ..)
  have htilt {t : X} (ht : t ∈ closedBall (0 : X) r) : ‖t.1‖ ≤ R/2 :=
    (norm_fst_le t).trans ((mem_closedBall_zero_iff.mp ht).trans ((min_le_right ..).trans (min_le_left ..)))
  have hsmall (t : X) (ht : t ∈ closedBall (0 : X) r) (j : Fin D.count) :
      UnitAnnulusHorizontalChartSmall A (D.index j) (G j) (height t) s := by
    rw [hidx j]
    exact (hparam t (hsub ht) (parent j)).1
  obtain ⟨M,hM,hOrd⟩ := P.exists_ordinaryEndpointJetBound hH
    (isCompact_unitAnnulusGaugeComparisonCore (B := B) (d := d) (n := n) P.threshold)
    (unitAnnulusGaugeComparisonCore_subset_interior (B := B) (d := d) (n := n) P.threshold_pos)
  obtain ⟨N,hN,hAng⟩ := P.exists_ordinaryAngularChartJetBound hH
  choose Cg Ch hCg hCh hGauge using exists_physicalNormalizedSliceComparison A hsphere k hl hcone P M hM
  refine ⟨R,η,r,hR,hRcap.trans (min_le_left ..),hη,hηcap.trans (min_le_left ..),hr,Cg 0,hCg 0,
    fun m => P.bound m + N (m+1)*Cg 0, fun m => add_nonneg (P.bound_nonneg m) (mul_nonneg (hN _) (hCg 0)),?_⟩
  intro t ht t' ht'
  let a := ‖t'-t‖
  have ha : a ∈ Icc (0 : ℝ) 1 := ⟨norm_nonneg _,(norm_sub_le t' t).trans
    ((add_le_add (mem_closedBall_zero_iff.mp ht') (mem_closedBall_zero_iff.mp ht)).trans
      (by linarith only [hhalf]))⟩
  have hP (j : Fin D.count) := And.intro ((hsmall t ht j).mono hsP) ((hsmall t' ht' j).mono hsP)
  have hj (j : Fin D.count) (m : ℕ) (p : ℝ × Vec l × Vec n) (hp : p ∈ G j) :
      ‖iteratedFDeriv ℝ m (unitAnnulusHorizontalChartField A (D.index j) (height t)) p‖ ≤ H m ∧
      ‖iteratedFDeriv ℝ m (unitAnnulusHorizontalChartField A (D.index j) (height t') -
        unitAnnulusHorizontalChartField A (D.index j) (height t)) p‖ ≤ H m * a := by
    rw [hidx j]
    exact ⟨((hparam t (hsub ht) (parent j)).2 p hp m).1,
      ((hparam t' (hsub ht') (parent j)).2 p hp m).2 t (hsub ht)⟩
  have hreal := P.compare (height t) (height t') hP ha hj
  obtain ⟨F⟩ := hreal.exists_gaugeEndpointFields
  have href j m p hp := (hj j m p hp).1
  obtain ⟨g₀,g₁,v₀,v₁,hpair,hjets,q',hg',hv',hn',hnear'⟩ :=
    normalizedTangentSlicePair_with_angularJets_of_gaugeData A hsphere k hl hcone P t.1
      (linkDirection (v t.2)) F Cg Ch (fun m => hGauge m F ha.1 ha.2 (hOrd _ _ _ hP href F))
      hP hR (hRcap.trans (min_le_right ..)) hη₁ (hdata (height t) (hsmall t ht))
      (hdata (height t') (hsmall t' ht')) (hηcap.trans (min_le_right ..)) (htilt ht)
      hreal N hN (fun j p hp z hz => hAng _ _ _ hP href F j z hz p hp)
  obtain ⟨q,hq,hq',hunique,hg,hjet⟩ := hpair.exists_smallTangentGauges
    (t := t) (t' := t') hjets q' hg' hv' hn' hnear'
  exact ⟨q,q',hq,hq',hunique,hg,hjet⟩

end Schauder.Analyticity
