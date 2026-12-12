import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationBalance

/-! # Independence of the representatives in the physical translation source -/
namespace Schauder.Analyticity
open Filter MeasureTheory Metric Set
open scoped Topology
noncomputable section
variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 768
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1600000

open private translationCoefficient_congr_germ translationOp_congr_germ
  from Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceIdentityLocal
open private physicalTranslationValueCoefficient_eq_zero
  from Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationSourceTaylorBalance

/-- The physical source is independent of the chosen continuous representative
of all three weak fields and of the additive constant in the translation mode. -/
theorem simonTranslationSource_eqOn_of_ae_eq_add_const (D : AnnularChartCover A)
    (hs : ∀ θ : Γ, ‖θ.val‖=1) (v : linkDegreeOneSubspace A k → NormalSection Γ)
    (hk : k=l+1) (hl : 0<l) (hc : is_minimal_cone_link A) {Ω : Set (Point n)} (hΩ : IsOpen Ω)
    {a a' : Point n → Vec d} {b b' : Point n → linkDegreeOneSubspace A k}
    {H H' : Point n → C(Γ,Vec d)} (c : Vec d)
    (ha : a =ᵐ[volume.restrict Ω] fun p => a' p + c) (hb : b =ᵐ[volume.restrict Ω] b')
    (hH : H =ᵐ[volume.restrict Ω] H')
    (h₁ : ContinuousOn a Ω) (h₁' : ContinuousOn a' Ω)
    (h₂ : ContinuousOn b Ω) (h₂' : ContinuousOn b' Ω)
    (h₃ : ContinuousOn H Ω) (h₃' : ContinuousOn H' Ω) :
    EqOn (simonTranslationSource A hs D v hk hl hc a b H)
      (simonTranslationSource A hs D v hk hl hc a' b' H') Ω := by
  let A' (p : Point n) := a' p + c
  have ea := Measure.eqOn_open_of_ae_eq ha hΩ h₁ (h₁'.add continuousOn_const)
  have eb := Measure.eqOn_open_of_ae_eq hb hΩ h₂ h₂'
  have eH := Measure.eqOn_open_of_ae_eq hH hΩ h₃ h₃'
  have da (u : Point n) : dirDeriv u A' = dirDeriv u a' := by
    funext q
    simp only [dirDeriv,A',fderiv_add_const]
  have he (q : Point n) (hq : q ∈ Ω) (w : Vec d) (j : Fin (n+1)) :
      simonPhysicalAmplitudeCoefficient A D v hk a b H w 0 0 j.succ q =
      simonPhysicalAmplitudeCoefficient A D v hk a' b' H' w 0 0 j.succ q := by
    have hf := translationCoefficient_congr_germ (v := v) D hk
      (Filter.mem_of_superset (hΩ.mem_nhds hq) (fun q hq => ea hq))
      (Filter.mem_of_superset (hΩ.mem_nhds hq) (fun q hq => eb hq))
      (Filter.mem_of_superset (hΩ.mem_nhds hq) (fun q hq => eH hq)) w j
    apply hf.trans
    simp only [simonPhysicalAmplitudeCoefficient,simonPhysicalAmplitudeChartCoefficient,simonPhysicalFieldJet,
      fderiv_add_const]
  intro p hp
  have hd (w : Vec d) (j : Fin (n+1)) :
      dirDeriv (coordDir n j) (simonPhysicalAmplitudeCoefficient A D v hk a b H w 0 0 j.succ) p =
      dirDeriv (coordDir n j) (simonPhysicalAmplitudeCoefficient A D v hk a' b' H' w 0 0 j.succ) p := by
    have hnear : simonPhysicalAmplitudeCoefficient A D v hk a b H w 0 0 j.succ =ᶠ[𝓝 p]
        simonPhysicalAmplitudeCoefficient A D v hk a' b' H' w 0 0 j.succ :=
      Filter.mem_of_superset (hΩ.mem_nhds hp) (fun q hq => he q hq w j)
    exact congrArg (fun F : Point n →L[ℝ] ℝ => F (coordDir n j)) hnear.fderiv_eq
  have ht : translationOp k a p = translationOp k A' p :=
    translationOp_congr_germ (Filter.mem_of_superset (hΩ.mem_nhds hp) (fun q hq => ea hq))
  rw [simonTranslationSource,simonTranslationSource,ht]
  simp only [translationOp,da,simonPhysicalTestedBalance,
    physicalTranslationValueCoefficient_eq_zero,sub_zero,hd]

end
end Schauder.Analyticity
