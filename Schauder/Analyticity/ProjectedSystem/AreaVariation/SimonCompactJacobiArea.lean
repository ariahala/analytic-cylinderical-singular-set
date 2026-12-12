import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonCompactJacobiTest
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonCompactTestEnergies
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonCompactAreaDominationModel

/-! # The model area Hessian for smooth compactly supported tests -/

namespace Schauder.Analyticity
open MeasureTheory Set Metric
open scoped ContDiff
noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {U : Set (linkDegreeOneSubspace A k)} {K : Set (Point n)}

/-- The analytic conclusions needed for second variation. The cell and base
integrals use the original link atlas. -/
structure SimonCompactHessianBounds (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖=1)
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (R : ℝ) (u : SimonCompactJacobiTest A hs k K) : Prop where
  regularity : SimonModelDisplacementRegularity A (simonModelSliceDisplacement v u.translation u.label u.field)
  angular : ∀ p i, IntegrableOn (fun x => Real.sqrt (linkChartMetric (A.param i) x).det *
    simonModelDisplacedAreaHessian A (simonModelSliceDisplacement v u.translation u.label u.field) p i x)
    (A.integrationCell i)
  dominated : ∃ r : ℝ, 0 < r ∧ ∀ i, DominatedAreaVariation (simonModelAreaCellMeasure A (ball 0 R) i)
    (simonModelAreaIncrement A k (simonModelSliceDisplacement v u.translation u.label u.field) i) (ball 0 r)
  weighted : IntegrableOn (simonWeightedDisplacedAreaHessian A k (simonModelSliceDisplacement v
    u.translation u.label u.field)) (Ioi 0 ×ˢ ball 0 R)
  normal : IntegrableOn (simonConeNormalIndexDensity A hs u.translation u.label u.height) (Ioi 0 ×ˢ ball 0 R)
  translation : IntegrableOn (simonModelTranslationEnergyDensity A hs k u.translation) (Ioi 0 ×ˢ ball 0 R)
  high : IntegrableOn (simonModelHighEnergyDensity A hs k u.height) (Ioi 0 ×ˢ ball 0 R)

/-- Compact support in the open cylinder and smoothness of the three tests
give the local domination and integrability for the actual Gram Hessian. -/
theorem HasSimonGaugeModelGeometry.compactHessianBounds
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hmin : is_minimal_spherical_link A) (hk : 2 ≤ k) (hkl : k = l+1)
    (R : ℝ) (hK : IsCompact K) (hKR : K ⊆ Ioo 0 R ×ˢ ball 0 R) (u : SimonCompactJacobiTest A hs k K) :
    SimonCompactHessianBounds A hs v R u := by
  have hpos : ∀ p ∈ K, 0 < p.1 := fun p hp => (hKR hp).1.1
  have hHS := u.field_support hK.isClosed
  have hreg := hg.compactTestDisplacementRegularity hU h₀ u.translation u.label u.field
    u.smoothTranslation u.smoothLabel u.smoothHeight K hK hpos u.translationSupport u.labelSupport hHS
  obtain ⟨⟨r,hr,hdom⟩,hcell⟩ := hg.dominated_modelSliceArea_onCylinder hU h₀ hv u.translation u.label
    u.field R hK hpos u.translationSupport u.labelSupport hHS (u.smoothTranslation.of_le (by simp))
    (u.smoothLabel.of_le (by simp)) (fun i p _ x hx =>
      ((u.smoothHeight i).contDiffAt ((isOpen_univ.prod (A.param i).open_source).mem_nhds
        ⟨mem_univ p,hx⟩)).of_le (by simp))
  have hca := hK.of_isClosed_subset (isClosed_tsupport _) u.translationSupport
  have hcb := hK.of_isClosed_subset (isClosed_tsupport _) u.labelSupport
  have hd := u.contDiff_field.differentiable one_ne_zero
  have ha := u.smoothTranslation.of_le (m := 1) (by simp)
  have hb := u.smoothLabel.of_le (m := 1) (by simp)
  have hci := fun p (_ : 0 < p.1) => hcell p
  have hz : (0:ℝ) ∈ ball 0 r := mem_ball_self hr
  obtain ⟨hi,hhi⟩ := hg.integrableOn_compactTestIndices hU h₀ hv hmin hk hkl
    u.translation u.label u.field u.height (fun _ _ => rfl) u.high ha hb hca hcb hd (ball 0 R)
    isOpen_ball.measurableSet hreg hci hz hdom
  exact ⟨hreg,hcell,⟨r,hr,hdom⟩,integrableOn_simonWeightedDisplacedAreaHessian_of_dominated _ _ _ _ hz hdom,
    hi,(integrable_simonModelTranslationEnergyDensity A hs k u.translation ha hca).restrict,hhi⟩

/-- Smooth compact cylinder tests satisfy the three-integral second variation
formula. All the differentiation, domination and energy integrability
conditions for this formula follow from the geometric model and test data. -/
theorem HasSimonGaugeModelGeometry.deriv_deriv_modelArea_compactTest
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hmin : is_minimal_spherical_link A) (hk : 2 ≤ k) (hkl : k = l+1)
    (R : ℝ) (hK : IsCompact K) (hKR : K ⊆ Ioo 0 R ×ˢ ball 0 R) (u : SimonCompactJacobiTest A hs k K) :
    deriv (deriv (simonModelAreaDifferenceOnCylinder A k R
      (simonModelSliceDisplacement v u.translation u.label u.field))) 0 =
      (∫ p in Ioo (0:ℝ) R ×ˢ ball 0 R, simonModelTranslationEnergyDensity A hs k u.translation p) +
      (∫ p in Ioo (0:ℝ) R ×ˢ ball 0 R, p.1^(k+1) * ∑ j, ‖dirDeriv (coordDir n j) u.label p‖^2) +
      ∫ p in Ioo (0:ℝ) R ×ˢ ball 0 R, simonModelHighEnergyDensity A hs k u.height p := by
  obtain ⟨reg,cell,⟨r,hr,dom⟩,weighted,normal,tr,high⟩ := hg.compactHessianBounds hU h₀ hv hmin hk hkl R hK hKR u
  exact hg.deriv_deriv_modelArea_three_modes_onCylinder hU h₀ hv hmin hk hkl
    u.translation u.label u.field u.height (fun _ _ => rfl) u.high R K hK (fun _ hp => (hKR hp).1)
    u.translationSupport u.labelSupport (u.field_support hK.isClosed) (u.smoothTranslation.differentiable (by simp))
    (u.smoothLabel.of_le (by simp)) (u.contDiff_field.differentiable one_ne_zero) u.differentiable_angularL2
    reg (fun p _ => cell p) weighted normal tr high isOpen_ball (mem_ball_self hr) dom

open private modelSliceAreaIncrement_eq_zero_of_notMem_tsupport modelThreeEnergies_eq_zero_of_notMem_tsupport
  from Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonModelAreaJacobiOnCylinder

omit [CompactSpace Γ] in
/-- Outside the common support the radial weight times the link integral of
the Hessian vanishes, since the entire area increment vanishes there. -/
theorem SimonCompactJacobiTest.weightedHessian_eq_zero (u : SimonCompactJacobiTest A hs k K)
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hK : IsClosed K) {p : Point n} (hp : p ∉ K) :
    simonWeightedDisplacedAreaHessian A k (simonModelSliceDisplacement v u.translation u.label u.field) p = 0 := by
  let D := simonModelSliceDisplacement v u.translation u.label u.field
  have he (i : Fin A.count) (x : Vec l) : (fun t => simonModelAreaIncrement A k D i t (p,x)) = fun _ => 0 :=
    funext fun t => modelSliceAreaIncrement_eq_zero_of_notMem_tsupport u.translation u.label u.field
      (fun ht => hp (u.translationSupport ht)) (fun ht => hp (u.labelSupport ht))
      (fun ht => hp (u.field_support hK ht)) i t x
  unfold simonWeightedDisplacedAreaHessian
  rw [Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [← integral_const_mul]
  apply integral_eq_zero_of_ae
  filter_upwards with x
  have h := congrArg (fun f : ℝ → ℝ => deriv (deriv f) 0) (he i x)
  have hz : deriv (fun _ : ℝ => (0:ℝ)) = (fun _ => 0) := funext fun s => deriv_const s 0
  change deriv (deriv (fun t => simonModelAreaIncrement A k D i t (p,x))) 0 = deriv (deriv (fun _ : ℝ => (0:ℝ))) 0 at h
  rw [hz,deriv_const] at h
  simpa only [simonModelAreaIncrement,simonModelDisplacedAreaHessian,deriv_const_mul_field',
    deriv_const_mul_field,deriv_sub_const_fun,deriv_const,Pi.zero_apply,deriv_zero] using h

/-- Integrating the model Hessian on the support returns the three energies
on the finite cylinder. This form also applies directly to a mixed weak
variation after polarization. -/
theorem HasSimonGaugeModelGeometry.integral_modelHessian_compactTest
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hmin : is_minimal_spherical_link A) (hk : 2 ≤ k) (hkl : k = l+1)
    (R : ℝ) (hK : IsCompact K) (hKR : K ⊆ Ioo 0 R ×ˢ ball 0 R) (u : SimonCompactJacobiTest A hs k K) :
    (∫ p in K, simonWeightedDisplacedAreaHessian A k (simonModelSliceDisplacement v u.translation u.label u.field) p) =
      (∫ p in Ioo (0:ℝ) R ×ˢ ball 0 R, simonModelTranslationEnergyDensity A hs k u.translation p) +
      (∫ p in Ioo (0:ℝ) R ×ˢ ball 0 R, p.1^(k+1) * ∑ j, ‖dirDeriv (coordDir n j) u.label p‖^2) +
      ∫ p in Ioo (0:ℝ) R ×ˢ ball 0 R, simonModelHighEnergyDensity A hs k u.height p := by
  let D := simonModelSliceDisplacement v u.translation u.label u.field
  let Ω := Ioi (0:ℝ) ×ˢ ball (0 : Vec n) R
  let V := Ioo (0:ℝ) R ×ˢ ball (0 : Vec n) R
  have hm : MeasurableSet Ω := measurableSet_Ioi.prod isOpen_ball.measurableSet
  have hV : V ⊆ Ω := prod_mono Ioo_subset_Ioi_self Subset.rfl
  have restrict_energy (F : Point n → ℝ) (hf : ∀ p ∉ K, F p = 0) :
      (∫ p in Ω, F p) = ∫ p in V, F p :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm hV fun p hp => hf p (fun h => hp.2 (hKR h))
  have hz (p : Point n) (hp : p ∉ K) := modelThreeEnergies_eq_zero_of_notMem_tsupport hs u.translation u.label
    u.field u.height (fun _ _ => rfl) (fun ht => hp (u.translationSupport ht)) (fun ht => hp (u.labelSupport ht))
    (fun ht => hp (u.field_support hK.isClosed ht))
  have rc := hg.compactHessianBounds hU h₀ hv hmin hk hkl R hK hKR u
  have ht := hg.integral_simonWeightedDisplacedAreaHessian hU h₀ hv hmin hk hkl u.translation u.label u.field
    u.height (fun _ _ => rfl) u.high (u.smoothTranslation.differentiable (by simp))
    (u.smoothLabel.of_le (by simp)) (hK.of_isClosed_subset (isClosed_tsupport _) u.labelSupport)
    (fun p hp => (hKR (u.labelSupport hp)).1.1) (u.contDiff_field.differentiable one_ne_zero)
    u.differentiable_angularL2 (ball 0 R) rc.regularity (fun p _ => rc.angular p) rc.weighted
    rc.normal rc.translation rc.high
  have hcut : (∫ p in Ω, simonWeightedDisplacedAreaHessian A k D p) =
      ∫ p in K, simonWeightedDisplacedAreaHessian A k D p :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm (hKR.trans hV)
      (fun p hp => u.weightedHessian_eq_zero v hK.isClosed hp.2)
  rw [← hcut]
  exact ht.trans (by rw [restrict_energy _ (fun p hp => (hz p hp).1),
    restrict_energy _ (fun p hp => (hz p hp).2.1),restrict_energy _ (fun p hp => (hz p hp).2.2)])

/-- Polarization of two integrable compact high energies gives an integrable
weak high current for the original two fields. -/
theorem HasSimonGaugeModelGeometry.integrableOn_simonHighJacobiPairing_compactTest
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hmin : is_minimal_spherical_link A) (hk : 2 ≤ k) (hkl : k=l+1) (R : ℝ)
    (hK : IsCompact K) (hKR : K ⊆ Ioo 0 R ×ˢ ball 0 R) (u w : SimonCompactJacobiTest A hs k K) :
    IntegrableOn (simonHighJacobiPairing A hs k u.height w.height) (Ioo 0 R ×ˢ ball 0 R) := by
  have rc (c : ℝ) := (hg.compactHessianBounds hU h₀ hv hmin hk hkl R hK hKR (u.addScaled w c hK.isClosed)).high
  have hsub : Ioo (0:ℝ) R ×ˢ ball (0 : Vec n) R ⊆ Ioi 0 ×ˢ ball 0 R := prod_mono Ioo_subset_Ioi_self Subset.rfl
  have hi := (((rc 1).sub (rc (-1))).div_const 4).mono_measure (Measure.restrict_mono_set volume hsub)
  apply hi.congr
  filter_upwards with p
  change (_ - _) / 4 = simonHighJacobiPairing A hs k u.height w.height p
  apply (div_eq_iff (by norm_num : (4:ℝ) ≠ 0)).mpr
  exact (polarize_simonHighEnergy A hs k u.height w.height p
    (u.differentiable_angularL2 p) (w.differentiable_angularL2 p)).trans (mul_comm _ _)

end
end Schauder.Analyticity
