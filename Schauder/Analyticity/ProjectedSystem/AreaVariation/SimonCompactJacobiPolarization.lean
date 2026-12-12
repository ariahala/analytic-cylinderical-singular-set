import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonCompactJacobiArea

/-! # Polarization of the integrated area of compact cylinder tests -/

namespace Schauder.Analyticity
open Set MeasureTheory Metric Filter
open scoped ContDiff InnerProductSpace
noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖=1} {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {U : Set (linkDegreeOneSubspace A k)} {K : Set (Point n)}

/-- Pointwise density of the weak model current against a second test. -/
def simonThreeJacobiCurrents (u w : SimonCompactJacobiTest A hs k K) (p : Point n) : ℝ :=
  simonTranslationJacobiPairing A hs k u.translation w.translation p +
    p.1^(k+1) * simonTestGradientPairing u.label w.label p +
    simonHighJacobiPairing A hs k u.height w.height p

private def diagonal (u : SimonCompactJacobiTest A hs k K) (p : Point n) : ℝ :=
  simonModelTranslationEnergyDensity A hs k u.translation p +
    p.1^(k+1) * (∑ j, ‖dirDeriv (coordDir n j) u.label p‖^2) +
    simonModelHighEnergyDensity A hs k u.height p

private theorem integral_diagonal (hg : HasSimonGaugeModelGeometry A hs k n U v)
    (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0=0) (hmin : is_minimal_spherical_link A)
    (hk : 2 ≤ k) (hkl : k=l+1) (R : ℝ) (hK : IsCompact K) (hKR : K ⊆ Ioo 0 R ×ˢ ball 0 R)
    (u : SimonCompactJacobiTest A hs k K) :
    let V := Ioo (0:ℝ) R ×ˢ ball (0 : Vec n) R
    IntegrableOn (diagonal u) V ∧
    (∫ p in K, simonWeightedDisplacedAreaHessian A k
      (simonModelSliceDisplacement v u.translation u.label u.field) p) = ∫ p in V, diagonal u p := by
  intro V
  let B (p : Point n) := p.1^(k+1) * (∑ j, ‖dirDeriv (coordDir n j) u.label p‖^2)
  have hbc : Continuous B := by
    have hd (j : Fin (n+1)) : Continuous (dirDeriv (coordDir n j) u.label) :=
      (u.smoothLabel.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (continuous_fst.pow (k+1)).mul (continuous_finsetSum Finset.univ fun j _ => (hd j).norm.pow 2)
  have hbs : HasCompactSupport B := hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
    (fun p hp => by
      by_contra hn
      have ht : p ∉ tsupport u.label := fun ht => hn (u.labelSupport ht)
      exact hp (by simp [B,dirDeriv,fderiv_of_notMem_tsupport ℝ ht])) hK.isClosed)
  have hb : IntegrableOn B V := (hbc.integrable_of_hasCompactSupport hbs).restrict
  have rc := hg.compactHessianBounds hU h₀ hv hmin hk hkl R hK hKR u
  have hsub : V ⊆ Ioi 0 ×ˢ ball 0 R := prod_mono Ioo_subset_Ioi_self Subset.rfl
  have ha := rc.translation.mono_set hsub
  have hh := rc.high.mono_set hsub
  refine ⟨(ha.add hb).add hh,?_⟩
  rw [hg.integral_modelHessian_compactTest hU h₀ hv hmin hk hkl R hK hKR u]
  exact ((integral_add (ha.add hb) hh).trans
    (congrArg (· + ∫ p in V, simonModelHighEnergyDensity A hs k u.height p) (integral_add ha hb))).symm

private theorem diagonal_sub (u w : SimonCompactJacobiTest A hs k K) (hK : IsClosed K) (p : Point n) :
    diagonal (u.addScaled w 1 hK) p - diagonal (u.addScaled w (-1) hK) p = 4 * simonThreeJacobiCurrents u w p := by
  have tp := polarize_simonTranslationEnergy A hs k u.translation w.translation p
    (u.smoothTranslation.differentiable (by simp) p) (w.smoothTranslation.differentiable (by simp) p)
  have bp := polarize_simonDegreeOneEnergy A u.label w.label p
    (u.smoothLabel.differentiable (by simp) p) (w.smoothLabel.differentiable (by simp) p)
  have hp := polarize_simonHighEnergy A hs k u.height w.height p
    (u.differentiable_angularL2 p) (w.differentiable_angularL2 p)
  simp only [diagonal,SimonCompactJacobiTest.addScaled,one_smul,neg_one_smul,← sub_eq_add_neg,
    simonThreeJacobiCurrents]
  linarith

/-- The difference of the two genuine diagonal Gram Hessians gives the
translation, label and complementary Jacobi forms on the cylinder. -/
theorem HasSimonGaugeModelGeometry.polarize_compactTestHessians
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0=0)
    (hmin : is_minimal_spherical_link A) (hk : 2 ≤ k) (hkl : k=l+1) (R : ℝ)
    (hK : IsCompact K) (hKR : K ⊆ Ioo 0 R ×ˢ ball 0 R) (u w : SimonCompactJacobiTest A hs k K) :
    ((∫ p in K, simonWeightedDisplacedAreaHessian A k (simonModelSliceDisplacement v
      (u.translation+w.translation) (u.label+w.label) (u.field+w.field)) p) -
      (∫ p in K, simonWeightedDisplacedAreaHessian A k (simonModelSliceDisplacement v
      (u.translation-w.translation) (u.label-w.label) (u.field-w.field)) p)) / 4 =
      ∫ p in Ioo (0:ℝ) R ×ˢ ball 0 R, simonThreeJacobiCurrents u w p := by
  obtain ⟨ip,ep⟩ := integral_diagonal hg hU h₀ hv hmin hk hkl R hK hKR (u.addScaled w 1 hK.isClosed)
  obtain ⟨im,em⟩ := integral_diagonal hg hU h₀ hv hmin hk hkl R hK hKR (u.addScaled w (-1) hK.isClosed)
  have atr (c : ℝ) : (u.addScaled w c hK.isClosed).translation = u.translation + c • w.translation := rfl
  have alb (c : ℝ) : (u.addScaled w c hK.isClosed).label = u.label + c • w.label := rfl
  simp only [SimonCompactJacobiTest.field_addScaled,atr,alb,one_smul,neg_one_smul,← sub_eq_add_neg] at ep em
  have hf : u.field + (-1 : ℝ) • w.field = u.field - w.field := by
    funext p; apply ContinuousMap.ext; intro θ
    change u.field p θ + (-1 : ℝ) • w.field p θ = u.field p θ - w.field p θ
    rw [neg_one_smul,sub_eq_add_neg]
  rw [hf] at em
  rw [ep,em,← integral_sub ip im,← integral_div]
  apply integral_congr_ae
  filter_upwards with p
  exact (div_eq_iff (by norm_num : (4:ℝ) ≠ 0)).mpr (by linarith [diagonal_sub u w hK.isClosed p])

end
end Schauder.Analyticity
