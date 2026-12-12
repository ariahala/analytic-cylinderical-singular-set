import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceIdentity

/-! # Full-amplitude local translation balance -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {U : Set (linkDegreeOneSubspace A k)} {K : Set (Point n)}

open private physicalTranslationValueCoefficient_eq_zero
  from Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationSourceTaylorBalance

private theorem translationCoefficient_congr_germ (D : AnnularChartCover A) (hkl : k = l+1)
    {a a' : Point n → Vec d} {b b' : Point n → linkDegreeOneSubspace A k}
    {H H' : Point n → C(Γ,Vec d)} {p : Point n}
    (ha : a =ᶠ[𝓝 p] a') (hb : b =ᶠ[𝓝 p] b') (hH : H =ᶠ[𝓝 p] H')
    (w : Vec d) (j : Fin (n+1)) :
    simonPhysicalAmplitudeCoefficient A D v hkl a b H w 0 0 j.succ p =
      simonPhysicalAmplitudeCoefficient A D v hkl a' b' H' w 0 0 j.succ p := by
  have hjet (i : Fin A.count) (x : Vec l) :
      simonPhysicalFieldJet A a b H p i x = simonPhysicalFieldJet A a' b' H' p i x := by
    have he : (fun y => H y (A.param i x)) =ᶠ[𝓝 p] fun y => H' y (A.param i x) :=
      hH.mono fun y hy => congrArg (fun f : C(Γ,Vec d) => f (A.param i x)) hy
    simp only [simonPhysicalFieldJet, ha.fderiv_eq, hb.fderiv_eq, hb.eq_of_nhds,
      hH.eq_of_nhds, he.fderiv_eq]
  simp only [simonPhysicalAmplitudeCoefficient,simonPhysicalAmplitudeChartCoefficient,hjet]

private theorem translationOp_congr_germ {a a' : Point n → Vec d} {p : Point n}
    (ha : a =ᶠ[𝓝 p] a') :
    translationOp k a p = translationOp k a' p := by
  have h₁ (e : Point n) : dirDeriv e a =ᶠ[𝓝 p] dirDeriv e a' :=
    ha.fderiv.mono fun _ he => congrArg (fun L : Point n →L[ℝ] Vec d => L e) he
  have h₂ (e : Point n) : dirDeriv e (dirDeriv e a) p = dirDeriv e (dirDeriv e a') p :=
    congrArg (fun L : Point n →L[ℝ] Vec d => L e) (h₁ e).fderiv_eq
  simp only [translationOp,h₂,(h₁ (radialDir n)).eq_of_nhds]

variable [CompactSpace Γ]

set_option maxHeartbeats 900000 in
/-- At amplitude one the signed source is the negative Gram-normalized divergence of the
physical Taylor remainder. Admissibility and the first variation are local at the base point. -/
theorem HasSimonGaugeModelGeometry.translationSource_eq_neg_divergence_weightedFluxRemainder
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hcone : is_minimal_cone_link A) (hk : 2 ≤ k) (hkl : k = l+1) (R : ℝ)
    (D : AnnularChartCover A) (chart : NormalizedLinkChart A k)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d))
    (p : Point n) (hp : p ∈ Ioo (0 : ℝ) R ×ˢ ball (0 : Vec n) R)
    (hK : IsCompact K) (hKR : K ⊆ Ioo 0 R ×ˢ ball 0 R) (u : SimonCompactJacobiTest A hs k K)
    (ha : u.translation =ᶠ[𝓝 p] a) (hb : u.label =ᶠ[𝓝 p] b) (hH : u.field =ᶠ[𝓝 p] H)
    (hrem : ∀ j i, DifferentiableAt ℝ (simonTranslationWeightedFluxRemainder D v hkl a b H j
      (stdOrthonormalBasis ℝ (Vec d) i)) p) :
    simonTranslationSource A hs D v hkl (by omega) hcone a b H p =
      -((simonTranslationGramEquiv A hs (by omega) hcone).symm (simonJacobiCurrentVector fun w =>
        (∑ j, dirDeriv (coordDir n j) (simonTranslationWeightedFluxRemainder D v hkl a b H j w) p) /
          p.1^(k-2))) := by
  let F (s : ℝ) (j : Fin (n+1)) (w : Vec d) :=
    simonPhysicalAmplitudeCoefficient A D v hkl (s • a) (s • b) (s • H) w 0 0 j.succ
  let C (j : Fin (n+1)) (w : Vec d) := simonPhysicalAmplitudeCoefficient A D v hkl a b H w 0 0 j.succ
  let T (j : Fin (n+1)) (w : Vec d) (q : Point n) := deriv (fun s => simonTranslationTrialFlux D v hkl u j w s q) 0
  let N := simonTranslationWeightedFluxRemainder D v hkl a b H
  let S (B : Fin (n+1) → Vec d → Point n → ℝ) (w : Vec d) :=
    (∑ j, dirDeriv (coordDir n j) (B j w) p) / p.1^(k-2)
  let G := (simonTranslationGramEquiv A hs (by omega) hcone).symm
  obtain ⟨hT,hlin⟩ := hg.divergence_translationTrialFlux_deriv_zero hU h₀ hv hcone hk hkl R hK hKR D u p hp
  change G (simonJacobiCurrentVector (S T)) = p.1 • translationOp k u.translation p at hlin
  rw [translationOp_congr_germ ha] at hlin
  let z : chart.domain := ⟨0,chart.zero_mem⟩
  have h₀v : v z.val = (chart.height z).val := hv.trans chart.height_zero.symm
  have hF₀ (j : Fin (n+1)) (w : Vec d) (q : Point n) : F 0 j w q = 0 := by
    change simonPhysicalAmplitudeCoefficient A D v hkl ((0 : ℝ) • a) ((0 : ℝ) • b) ((0 : ℝ) • H) w 0 0 j.succ q = 0
    have hz : (0 : ℝ) • H = 0 := by
      funext y
      ext θ : 1
      simp only [Pi.smul_apply,Pi.zero_apply,ContinuousMap.smul_apply,ContinuousMap.zero_apply,zero_smul]
    simp only [hz,zero_smul]
    exact hg.translationCoefficient_constantCylinder hU D hkl (by omega) 0 z.val h₀ (chart.height z)
      (chart.minimal z) h₀v w j.succ q
  have hF₁ (j : Fin (n+1)) (w : Vec d) (q : Point n) : F 1 j w q = C j w q := by
    simp only [F,C,one_smul]
  have hnear (j : Fin (n+1)) (w : Vec d) :
      C j w =ᶠ[𝓝 p] fun q => N j w q + T j w q := by
    filter_upwards [ha.eventually_nhds,hb.eventually_nhds,hH.eventually_nhds] with q hqa hqb hqH
    have he (s : ℝ) : simonTranslationTrialFlux D v hkl u j w s q = F s j w q :=
      translationCoefficient_congr_germ D hkl
        (hqa.mono fun y hy => congrArg (s • ·) hy)
        (hqb.mono fun y hy => congrArg (s • ·) hy)
        (hqH.mono fun y hy => congrArg (s • ·) hy) w j
    change C j w q = (F 1 j w q - F 0 j w q - deriv (fun s => F s j w q) 0) +
      deriv (fun s => simonTranslationTrialFlux D v hkl u j w s q) 0
    simp only [he,hF₁,hF₀,sub_zero,sub_add_cancel]
  let e := stdOrthonormalBasis ℝ (Vec d)
  have hS (i) : S C (e i) = S N (e i) + S T (e i) := by
    let w := e i
    have hj (j : Fin (n+1)) : dirDeriv (coordDir n j) (C j w) p =
        dirDeriv (coordDir n j) (N j w) p + dirDeriv (coordDir n j) (T j w) p := by
      change fderiv ℝ _ p _ = _
      rw [(hnear j w).fderiv_eq, fderiv_fun_add (hrem j i) (hT j w)]
      rfl
    change S C w = S N w + S T w
    simp only [S,hj,Finset.sum_add_distrib,add_div]
  have hvec : simonJacobiCurrentVector (S C) =
      simonJacobiCurrentVector (S N) + simonJacobiCurrentVector (S T) := by
    change (∑ i, S C (e i) • e i) = (∑ i, S N (e i) • e i) + ∑ i, S T (e i) • e i
    simp only [hS,add_smul,Finset.sum_add_distrib]
  have hbal (w : Vec d) : simonPhysicalTestedBalance A D v hkl a b H w 0 0 p / p.1^(k-2) = S C w := by
    rw [simonPhysicalTestedBalance, physicalTranslationValueCoefficient_eq_zero,sub_zero]
  simp only [simonTranslationSource,hbal]
  change p.1 • translationOp k a p - G (simonJacobiCurrentVector (S C)) = -G (simonJacobiCurrentVector (S N))
  rw [← hlin,hvec,map_add]
  abel

/-- Remove the conical volume weight from the divergence of a scalar current on a positive
cylinder, retaining the radial correction. -/
theorem scaled_weighted_divergence_eq_radial_add {p : Point n} (hp : 0 < p.1)
    (hl : 0 < l) (hkl : k = l+1) (B M : Fin (n+1) → Point n → ℝ)
    (hB : ∀ j, B j =ᶠ[𝓝 p] fun q => q.1^l * M j q) (hM : ∀ j, DifferentiableAt ℝ (M j) p) :
    (∑ j, dirDeriv (coordDir n j) (B j) p) / p.1^(k-2) =
      (l : ℝ) * M 0 p + p.1 * ∑ j, dirDeriv (coordDir n j) (M j) p := by
  have hj (j : Fin (n+1)) : dirDeriv (coordDir n j) (B j) p =
      dirDeriv (coordDir n j) (fun q => q.1^l * M j q) p :=
    congrArg (fun L : Point n →L[ℝ] ℝ => L (coordDir n j)) (hB j).fderiv_eq
  simp only [hj]
  apply (div_eq_iff (pow_ne_zero _ hp.ne')).2
  apply mul_left_cancel₀ hp.ne'
  rw [radial_mul_divergence_pow l M p hM,show l = k-2+1 by omega,pow_succ]
  ring

end
end Schauder.Analyticity
