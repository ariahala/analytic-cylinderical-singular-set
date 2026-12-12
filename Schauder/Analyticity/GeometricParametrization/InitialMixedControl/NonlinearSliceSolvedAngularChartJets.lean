import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceTangentGaugeRigidity
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeAngularChartJets
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeAngularSubstitution

/-! # Angular comparison of the two normalized unit slices -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

variable {l d n : ℕ} {Γ : Set (Vec d)} [CompactSpace Γ]

/-- The actual unit normal fields are smooth on the finite chart cores, with
all angular derivatives of their signed difference bounded there. -/
def UnitSliceAngularJetComparison {A : LinkAtlas l Γ} (C : AnnularChartCover A)
    (v₀ v₁ : C(Γ, Vec d)) (K : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ j p, p ∈ closedBall (C.center j) (C.radius j) →
    ContDiffAt ℝ ∞ (fun q => v₀ (A.param (C.index j) q)) p ∧
    ContDiffAt ℝ ∞ (fun q => v₁ (A.param (C.index j) q)) p ∧
    ∀ m, ‖iteratedFDeriv ℝ m (fun q => v₁ (A.param (C.index j) q) - v₀ (A.param (C.index j) q)) p‖ ≤ K m * a

set_option cleanup.letToHave false in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 1700000 in
/-- For the same normalized tangent and witness unit slices, a change of trial
costs the displacement of the two solved gauges times one additional reference
derivative. The remaining error is the full chart jet variation at equal trial. -/
theorem normalizedTangentSlicePair_with_angularJets_of_gaugeData
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (k : ℕ) (hl : 0 < l) (hcone : is_minimal_cone_link A) {C : AnnularChartCover A}
    {Θ : ↥(linkDegreeOneSubspace A k) × Γ → Vec d}
    {T : ↥(linkDegreeOneSubspace A k) × Γ → Vec d →L[ℝ] Vec d}
    {G : Fin C.count → Set (ℝ × Vec l × Vec n)} {H : ℕ → ℝ}
    (P : UnitAnnulusPhysicalComparisonAtlas C Θ T G H) (L : Vec n →L[ℝ] Vec d) (Q : Γ → Vec d)
    {h₁ : UnitAnnulusPhysicalBase Γ n → Vec d} {a R η : ℝ}
    (F : UnitAnnulusGaugeEndpointFields P (tangentHorizontalHeight L Q) h₁ a) (Cg Ch : ℕ → ℝ)
    (hComp : ∀ m, HasUnitAnnulusNormalizedComparison A hsphere k hl hcone P F m (Cg m) (Ch m))
    (hP : ∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) (tangentHorizontalHeight L Q) P.threshold ∧
      UnitAnnulusHorizontalChartSmall A (C.index j) (G j) h₁ P.threshold)
    (hR : 0 < R) (hRP : R ≤ P.threshold/2) (hη : η ≤ 1/8)
    (h₀data : HasPhysicalGaugeComparisonData A hsphere k hl hcone Θ T (tangentHorizontalHeight L Q) R η)
    (h₁data : HasPhysicalGaugeComparisonData A hsphere k hl hcone Θ T h₁ R η)
    (hηP : η ≤ P.tolerance/2) (hL : ‖L‖ ≤ R/2)
    (hreal : P.Realizes (tangentHorizontalHeight L Q) h₁ a)
    (M : ℕ → ℝ) (hM : ∀ m, 0 ≤ M m)
    (hOrd : ∀ (j : Fin C.count) (p : Vec l), p ∈ closedBall (C.center j) (C.radius j) →
      ∀ t : Vec d × ↥(linkDegreeOneSubspace A k), ‖t‖ ≤ P.threshold/2 → ∀ m,
      ‖iteratedFDeriv ℝ m (unitAnnulusRootNormalChart A (C.index j) F.root 0) (t.1,(t.2,p),(1,0))‖ ≤ M m) :
    ∃ g₀ g₁ v₀ v₁, IsNormalizedTangentAngularSlicePair A hsphere k Θ T L Q h₁ a Cg Ch R η g₀ g₁ v₀ v₁ ∧
      UnitSliceAngularJetComparison C (v₀ (1,0)) (v₁ (1,0)) (fun m => P.bound m + M (m+1) * Cg 0) a ∧
      ∃ q : PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k),
        (q.center,q.label) = g₁ (1,0) ∧ q.normal = v₁ (1,0) ∧
        q.IsNormalized A hsphere k Θ T h₁ 1 (0 : Vec n) ∧
        ∀ θ, (q.horizontalRadius θ,q.horizontalAngle θ,q.normal θ) ∈
          ball (unitAnnulusPhysicalModel (1,θ,(0 : Vec n))) η := by
  obtain ⟨g₀,g₁,v₀,v₁,hpair,hroot,hnear⟩ := normalizedTangentSlicePair_with_unitFields_of_gaugeData
    A hsphere k hl hcone P L Q F Cg Ch hComp hP hR hRP hη h₀data h₁data hηP hL
  refine ⟨g₀,g₁,v₀,v₁,hpair,?_,hnear⟩
  let B := ↥(linkDegreeOneSubspace A k)
  let e : Point n := (1,0)
  let t₀ := g₀ e
  let t₁ := g₁ e
  have he : e ∈ unitAnnulusNormalizedBase n :=
    ⟨⟨by norm_num [e],by norm_num [e]⟩,mem_ball_self (by norm_num)⟩
  have hnormalized := hpair.1
  have hgeom := hnormalized.2.2.2.2.1 e he
  have ht₀ : ‖t₀‖ ≤ P.threshold/2 := (mem_ball_zero_iff.mp hgeom.1).le.trans hRP
  have ht₁ : ‖t₁‖ ≤ P.threshold/2 := (mem_ball_zero_iff.mp hgeom.2.1).le.trans hRP
  have hg : ‖t₁-t₀‖ ≤ Cg 0 * a := by
    have h := ((hnormalized.2.2.2.2.2 0 0 le_rfl zero_le_one).1.1 0 le_rfl e he)
    simpa only [norm_iteratedFDeriv_zero, Pi.sub_apply] using h
  intro j p hp
  let f (s : ℝ) := unitAnnulusRootNormalChart A (C.index j) F.root s
  let x (t : Vec d × B) (q : Vec l) : UnitAnnulusSliceParameters B l d n := (t.1,(t.2,q),e)
  have hx (t : Vec d × B) : ContDiff ℝ ∞ (x t) :=
    contDiff_const.prodMk ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)
  have hjets (t : Vec d × B) (ht : ‖t‖ ≤ P.threshold/2) :=
    hreal.chartJets F hP j (x t p) ((norm_fst_le t).trans_lt (ht.trans_lt (half_lt_self P.threshold_pos)))
      ((norm_snd_le t).trans_lt (ht.trans_lt (half_lt_self P.threshold_pos))) hp
      ⟨by norm_num [x,e],by norm_num [x,e]⟩ (mem_ball_self (by norm_num))
  have hs₀ (t : Vec d × B) (ht : ‖t‖ ≤ P.threshold/2) : ContDiffAt ℝ ∞ (f 0) (x t p) :=
    (hjets t ht).1 0 (by constructor <;> norm_num)
  have hs₁ : ContDiffAt ℝ ∞ (f 1) (x t₁ p) := (hjets t₁ ht₁).1 1 (by constructor <;> norm_num)
  have h₀ : (fun q => v₀ e (A.param (C.index j) q)) = (f 0) ∘ (x t₀) :=
    funext fun q => (hroot (A.param (C.index j) q)).1
  have h₁ : (fun q => v₁ e (A.param (C.index j) q)) = (f 1) ∘ (x t₁) :=
    funext fun q => (hroot (A.param (C.index j) q)).2
  refine ⟨?_,?_,?_⟩
  · change ContDiffAt ℝ ∞ (fun q => v₀ e (A.param (C.index j) q)) p
    rw [h₀]
    exact (hs₀ t₀ ht₀).comp p (hx t₀).contDiffAt
  · change ContDiffAt ℝ ∞ (fun q => v₁ e (A.param (C.index j) q)) p
    rw [h₁]
    exact hs₁.comp p (hx t₁).contDiffAt
  intro m
  have hd := norm_angularJet_sub_at_trials_le (f 0) (f 1) p e t₀ t₁ m (P.threshold/2) (M (m+1))
    (P.bound m * a) ht₀ ht₁ hs₀ hs₁ (fun t ht => hOrd j p hp t ht (m+1)) ((hjets t₁ ht₁).2 m)
  have hδ : (fun q => v₁ e (A.param (C.index j) q) - v₀ e (A.param (C.index j) q)) =
      (fun q => f 1 (x t₁ q) - f 0 (x t₀ q)) :=
    funext fun q => congrArg₂ (· - ·) (congrFun h₁ q) (congrFun h₀ q)
  rw [show ((1,0) : Point n) = e from rfl,hδ]
  calc
    _ ≤ P.bound m * a + M (m+1) * ‖t₁-t₀‖ := hd
    _ ≤ P.bound m * a + M (m+1) * (Cg 0 * a) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hg (hM (m+1)))
    _ = (P.bound m + M (m+1) * Cg 0) * a := by ring

end Schauder.Analyticity
