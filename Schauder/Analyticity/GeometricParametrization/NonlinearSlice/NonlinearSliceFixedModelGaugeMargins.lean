import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceFixedModelGaugeData
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeNormalizedPair
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonWitnessMovingIntersectionComparison

/-! # Trial and root margins for the fixed normalized link family -/

namespace Schauder.Analyticity

open Metric Set
open scoped NNReal

variable {l d n k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option cleanup.letToHave false in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 1500000 in
/-- The prescribed trial and root caps can be imposed before choosing a
horizontal height. The same moment-field estimates then apply to every
height within one common chart tolerance. -/
theorem SimonFixedTrialModelGeometry.exists_cappedPhysicalGaugeComparisonData
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A)
    {U : Set ↥(linkDegreeOneSubspace A k)} {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}
    (hU : IsOpen U) (h0 : 0 ∈ U) (hv : v 0 = 0) {D : AnnularChartCover A}
    {parent : Fin D.count → Fin (annularChartCover A).count}
    (hgeom : SimonFixedTrialModelGeometry (annularChartCover A) hsphere k n U v D parent)
    {Rmax ηmax smax : ℝ} (hRmax : 0 < Rmax) (hηmax : 0 < ηmax) (hsmax : 0 < smax) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let B := ↥(linkDegreeOneSubspace A k)
    let Θ := fun q : B × Γ => linkDirection (v q.1) q.2
    let T := fun q : B × Γ => linkPolarNormalTransportAt (v q.1) q.2
    ∃ R η s : ℝ, 0 < R ∧ R ≤ Rmax ∧ 0 < η ∧ η ≤ ηmax ∧ η ≤ 1/8 ∧ 0 < s ∧ s ≤ smax ∧
      ∀ u : UnitAnnulusPhysicalBase Γ n → Vec d,
        (∀ j, UnitAnnulusHorizontalChartSmall A (D.index j)
          (witnessHorizontalDomain (annularChartCover A) (parent j)) u s) →
        HasPhysicalGaugeComparisonData A hsphere k hl hcone Θ T u R η := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let B := ↥(linkDegreeOneSubspace A k)
  let _ : ContinuousSMul ℝ (Vec d × B) := Prod.continuousSMul
  let C := annularChartCover A
  obtain ⟨hCore,hΘ,hT,V,rfl,hV,_⟩ := hgeom
  let v := fun b => holderHeightSection C (V b)
  let Θ := fun q : B × Γ => linkDirection (v q.1) q.2
  let T := fun q : B × Γ => linkPolarNormalTransportAt (v q.1) q.2
  let htr := linkTranslationJetLinear_injective_of_minimalConeLink A hl hcone hsphere
  let q : ℝ≥0 := 1/16
  have hq : (q : ℝ) = 1/16 := by norm_num [q]
  obtain ⟨R,η,_,_,_,s,hR,hRcap,hη,hηcap,hη₁,_,_,_,hs,hscap,_,hSolve⟩ :=
    exists_fixedModelGaugeZeroData n hsphere hcone (by omega) hk C
      (show (1/2 : ℝ≥0) ≤ 1 by norm_num) V hv hV hU h0 hΘ hT D parent hCore
      q (by norm_num [q]) (by norm_num [q]) Rmax ηmax smax hRmax hηmax hsmax
  refine ⟨R,η,s,hR,hRcap,hη,hηcap,hη₁,hs,hscap,?_⟩
  intro u hu
  obtain ⟨hRts,hJets⟩ := hSolve u hu
  dsimp only [HasPhysicalGaugeComparisonData]
  intro e he
  have hr : e.1 ∈ Icc (1/2 : ℝ) 2 :=
    ⟨(by norm_num : (1/2 : ℝ) ≤ 3/4).trans he.1.1.le,he.1.2.le.trans (by norm_num)⟩
  have hy : e.2 ∈ closedBall (0 : Vec n) 1 :=
    closedBall_subset_closedBall (by norm_num : (1/2 : ℝ) ≤ 1) (ball_subset_closedBall he.2)
  obtain ⟨f,df,hd,hVal,_,hc,_⟩ := hJets e.1 hr e.2 hy
  let L := unitAnnulusGaugeModelEquiv A hsphere k e.1 htr ((by norm_num : 0 < (1/2 : ℝ)).trans_le hr.1)
  have heq : unitAnnulusGaugeModelEquiv A hsphere k (max (3/4) e.1) htr
      ((by norm_num : 0 < (3/4 : ℝ)).trans_le (le_max_left _ _)) = L := by
    dsimp only [L]
    congr 1
    exact max_eq_right he.1.1.le
  refine ⟨f, ?_⟩
  dsimp only [IsPhysicalGaugeComparisonField]
  refine ⟨?_, ?_, ?_⟩
  · intro t ht θ
    have hp : (e.1,θ,e.2) ∈ unitAnnulusClosedPhysicalCore Γ n (1/2) 2 1 := ⟨hr,mem_univ _,hy⟩
    obtain ⟨z,hz,_⟩ := hRts (e.1,θ,e.2) hp t ht
    exact ⟨⟨z,hz.1,hz.2⟩,hVal t ht θ⟩
  · rw [heq]
    calc
      _ ≤ (q : ℝ) * R := hc
      _ = R/16 := by rw [hq]; ring
  · intro t ht
    obtain ⟨hdiff,_,hpre,_⟩ := hd t ht
    rw [heq]
    change ‖L.symm.toContinuousLinearMap.comp
      (fderiv ℝ (fun x => unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A (f x))) t) -
        ContinuousLinearMap.id ℝ (Vec d × B)‖ ≤ _
    rw [hdiff.fderiv]
    exact hpre.trans_eq hq

end Schauder.Analyticity
