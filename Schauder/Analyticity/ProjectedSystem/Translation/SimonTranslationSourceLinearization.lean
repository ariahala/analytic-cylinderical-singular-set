import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationSourceEquation

/-! # Translation invariance and the first derivative of the translation source -/

namespace Schauder.Analyticity

open Set Metric
open scoped ContDiff

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖=1} {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {U : Set (linkDegreeOneSubspace A k)} {K : Set (Point n)}

open private translationOp_clm_comp from Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiGreen

/-- The signed source is unchanged by adding a constant ambient translation to any trial. -/
theorem simonTranslationSource_const_add (D : AnnularChartCover A) (hk : k=l+1)
    (hl : 0 < l) (hcone : is_minimal_cone_link A) (c : Vec d)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d)) :
    simonTranslationSource A hs D v hk hl hcone (fun x => c + a x) b H =
      simonTranslationSource A hs D v hk hl hcone a b H := by
  have hjet : ∀ p i x, simonPhysicalFieldJet A (fun z => c+a z) b H p i x =
      simonPhysicalFieldJet A a b H p i x := by
    intro p i x
    simp only [simonPhysicalFieldJet,fderiv_const_add]
  have hC (w : Vec d) (j : Fin ((n+1)+1)) :
      simonPhysicalAmplitudeCoefficient A D v hk (fun x => c + a x) b H w 0 0 j =
        simonPhysicalAmplitudeCoefficient A D v hk a b H w 0 0 j := by
    funext p
    simp only [simonPhysicalAmplitudeCoefficient,simonPhysicalAmplitudeChartCoefficient,hjet]
  have hdir (e : Point n) : dirDeriv e (fun x => c+a x) = dirDeriv e a := by
    funext p
    simp only [dirDeriv,fderiv_const_add]
  funext p
  simp only [simonTranslationSource,translationOp,hdir,simonPhysicalTestedBalance,hC]

variable [CompactSpace Γ]

/-- Along any admissible compact smooth variation the first derivative of the
complete signed translation source at the model vanishes, at every positive base point. -/
theorem HasSimonGaugeModelGeometry.hasDerivAt_translationSource_zero
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0=0)
    (hcone : is_minimal_cone_link A) (hk : 2 ≤ k) (hkl : k=l+1) (R : ℝ)
    (hK : IsCompact K) (hKR : K ⊆ Ioo 0 R ×ˢ ball 0 R) (D : AnnularChartCover A)
    (u : SimonCompactJacobiTest A hs k K) (p : Point n) (hp : p ∈ Ioo (0:ℝ) R ×ˢ ball (0 : Vec n) R) :
    HasDerivAt (fun t : ℝ => simonTranslationSource A hs D v hkl (by omega) hcone
      (t • u.translation) (t • u.label) (t • u.field) p) 0 0 := by
  have h := (hg.hasDerivAt_normalizedPhysicalLowBalances hU h₀ hv hcone hk hkl R hK hKR D u p hp).1
  have hlin (t : ℝ) : translationOp k (t • u.translation) p = t • translationOp k u.translation p := by
    exact congrFun (translationOp_clm_comp (k := k) (t • ContinuousLinearMap.id ℝ (Vec d))
      u.translation (u.smoothTranslation.of_le (by simp))) p
  unfold simonTranslationSource
  simp_rw [hlin, smul_comm p.1]
  simpa only [id_eq,one_smul,sub_self,Pi.sub_apply] using!
    (((hasDerivAt_id (0 : ℝ)).smul_const (p.1 • translationOp k u.translation p)).sub h)

end
end Schauder.Analyticity
