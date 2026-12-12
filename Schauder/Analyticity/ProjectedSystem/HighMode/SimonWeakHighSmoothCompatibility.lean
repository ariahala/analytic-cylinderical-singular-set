import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighSource
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighApproximation
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceTaylorCancellation

/-! # Agreement of the weak and smooth physical high sources -/

namespace Schauder.Analyticity
open Filter Module Set
open scoped InnerProductSpace Topology
noncomputable section
variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

open private highPhysicalTestedBalance_congr_germ from Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceTaylorCancellation

theorem SimonTranslationTrial.toWeakMixed_physicalHeight_germ {R : ℝ} (T : SimonTranslationTrial A hs k n R)
    (hm : (finrank ℝ (Vec l):ℝ)/2+2 < (s:ℝ)) {p : Point n} (hp : p ∈ cylinder n R) :
    T.toWeakMixed.physicalHeight hs hm =ᶠ[𝓝 p] T.field := by
  filter_upwards [(cylinderOpens n R).isOpen.mem_nhds hp] with q hq
  apply ContinuousMap.ext
  intro θ
  change weakTranslationFieldRep hs _ (T.sobolevHeight s q) θ = _
  rw [T.sobolevHeight_eq_smoothLinkSobolev s hq, weakTranslationFieldRep_smooth]
  exact T.heightSection_eq q hq θ

/-- On a smooth admissible trial the original geometric Riesz source
satisfies the weak physical characterization with the same order-zero value. -/
theorem SimonTranslationTrial.isPhysicalHighSource_simonHighSource {R : ℝ}
    (T : SimonTranslationTrial A hs k n R) (D : AnnularChartCover A)
    (hk : k = l+1) (hmin : is_minimal_spherical_link A)
    (hm : (finrank ℝ (Vec l):ℝ)/2+2 < (s:ℝ)) {p : Point n} (hp : p ∈ cylinder n R)
    (he : ∃ z, IsSimonHighEulerRepresentative A hs D v hk T.center T.label T.heightSection p z) :
    T.toWeakMixed.IsPhysicalHighSource hs D v hk hm p
      (simonHighSource A hs D v hk T.center T.label T.heightSection p he) := by
  have hh := simonScaledHighJacobi_mem_of_smooth_local (hs := hs) hmin (cylinderOpens n R).isOpen
    T.center T.label T.field T.heightSection T.smoothCenter T.smoothLabel T.smoothFieldChart
    T.heightSection_eq T.high hp
  refine ⟨(simonHighL2Space A k).sub_mem hh he.choose_spec.1,?_⟩
  intro η hη
  have hfield : simonJacobiFixedField A ∘ T.heightSection =ᶠ[𝓝 p] T.field := by
    filter_upwards [(cylinderOpens n R).isOpen.mem_nhds hp] with q hq
    exact ContinuousMap.ext (T.heightSection_eq q hq)
  have hc := highPhysicalTestedBalance_congr_germ (v := v) D hk
    (EventuallyEq.rfl (f := T.center)) (EventuallyEq.rfl (f := T.label))
    (hfield.trans (T.toWeakMixed_physicalHeight_germ hm hp).symm) (simonJacobiFixedField A η)
  rw [simonHighSource_pairing A hs D v hk _ _ _ p he η hη]
  unfold simonHighSourceTested simonHighEulerTested
  rw [hc]
  change _ - _ = ⟪simonWeakScaledHighJacobi A hs _ k (T.sobolevHeight s) p,_⟫_ℝ - _
  rw [simonWeakScaledHighJacobi_smooth A hs _ T hp]
  rfl

end
end Schauder.Analyticity
