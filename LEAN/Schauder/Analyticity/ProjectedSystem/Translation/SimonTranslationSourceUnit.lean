import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationSourceEquation
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialUnitTraces
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationOperators

/-! # The translation forcing for the unit-dilated center -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

noncomputable section
set_option cleanup.letToHave false
set_option maxHeartbeats 1500000

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {chart : NormalizedLinkChart A k} {hs : ∀ θ : Γ, ‖θ.val‖ = 1}
  {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
  {v : linkDegreeOneSubspace A k → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
  {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
  {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
  {P : SimonPhysicalSlice chart hs M Φ b v bounds σ τ ε R C Cs q}
  {D : AnnularChartCover A} {smallness distortion : ℝ}

/-- A stationary witness satisfies the center equation on the unit cylinder. The
physical source is composed with the dilation, with no extra amplitude factor. -/
theorem SimonPhysicalSlice.EmbeddedRegularSlice.unitCenter_translationOp_eq_source
    (E : P.EmbeddedRegularSlice D smallness distortion) (hM : IsMultiplicityOneStationary (k+n) M)
    (hk : k=l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A) (hτ : 0 < τ)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hg : HasSimonGaugeModelGeometry A hs k n U v)
    (hb : ∀ c : SimonAnnularCenter n τ, (P.gauge c.val).2 ∈ U)
    {p : Point n} (hp : p ∈ cylinder n 1) :
    translationOp k P.unitCenter p = p.1⁻¹ •
      simonTranslationSource A hs D v hk hl hcone (fun y => (P.gauge y).1)
        (fun y => (P.gauge y).2) P.height (spineRescale 0 (τ/16) p) := by
  let ρ := τ/16
  let T := spineRescale (0 : Vec n) ρ
  have hρ : 0 < ρ := div_pos hτ (by norm_num)
  have hT : T p ∈ cylinder n ρ := mapsTo_spineRescale_cylinder 0 hρ (by simp) hp
  have hc : T p ∈ Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ :=
    ⟨hT.1, ball_subset_ball (by dsimp [ρ]; linarith only [hτ]) hT.2⟩
  let c : SimonAnnularCenter n τ := ⟨T p,hc⟩
  have hreg : ContDiffAt ℝ 2 (fun y => (P.gauge y).1) (T p) :=
    (((P.gauge_smooth.mono (simonBase_subset_iUnion_physicalAnnularBaseBall τ)).contDiffAt
      ((isOpen_Ioo.prod isOpen_ball).mem_nhds hc)).fst).of_le (by simp)
  exact translationOp_spineRescale_eq_source (u := fun y => (P.gauge y).1)
    (f := simonTranslationSource A hs D v hk hl hcone (fun y => (P.gauge y).1)
      (fun y => (P.gauge y).2) P.height) k 0 hρ.ne' hp.1.1.ne' hreg
    (E.translationOp_eq_source hM hk hl hcone hU hg hb c)

end
end Schauder.Analyticity
