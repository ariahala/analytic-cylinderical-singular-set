import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonModelAreaJacobi

/-! # The three-mode area variation on the finite cylinder -/

namespace Schauder.Analyticity

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}
  {U : Set ↥(linkDegreeOneSubspace A k)}

/-- Chart area difference restricted to the finite base cylinder
`(0,R) × B_R`. The chart product measure already restricts the base to
positive radius and to the axial ball. -/
def simonModelAreaDifferenceOnCylinder (A : LinkAtlas l Γ) (k : ℕ) (R : ℝ)
    (D : ℝ → Point n → Γ → Vec d) (t : ℝ) : ℝ :=
  ∑ i : Fin A.count, ∫ z in {z : Point n × Vec l | z.1.1 < R},
    simonModelAreaIncrement A k D i t z ∂simonModelAreaCellMeasure A (Metric.ball 0 R) i

omit [CompactSpace Γ] in
private theorem modelSliceAreaIncrement_eq_zero_of_notMem_tsupport
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d))
    {p : Point n} (ha : p ∉ tsupport a) (hb : p ∉ tsupport b) (hH : p ∉ tsupport H)
    (i : Fin A.count) (t : ℝ) (x : Vec l) :
    simonModelAreaIncrement A k (simonModelSliceDisplacement v a b H) i t (p,x) = 0 := by
  let D := simonModelSliceDisplacement v a b H
  have he : D t =ᶠ[𝓝 p] D 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ha,
      notMem_tsupport_iff_eventuallyEq.mp hb,notMem_tsupport_iff_eventuallyEq.mp hH]
      with q h₁ h₂ h₃
    funext θ
    simp [D,simonModelSliceDisplacement,simonSlicePoint,h₁,h₂,h₃]
  have hf : simonHorizontalAccelerationFrame A (D t) p i x =
      simonHorizontalAccelerationFrame A (D 0) p i x := by
    funext j
    cases j with
    | inl j =>
      have he' : (fun q => D t q (A.param i x)) =ᶠ[𝓝 p] (fun q => D 0 q (A.param i x)) :=
        he.mono fun q hq => congrFun hq _
      simp only [simonHorizontalAccelerationFrame,Sum.elim_inl,dirDeriv,he'.fderiv_eq]
    | inr j => simp only [simonHorizontalAccelerationFrame,Sum.elim_inr,he.eq_of_nhds]
  change p.1^(k-1) * (_ * (simonModelDisplacedAreaDensity A D p i x t -
    simonModelDisplacedAreaDensity A D p i x 0)) = 0
  simp [simonModelDisplacedAreaDensity,hf]

omit [CompactSpace Γ] in
private theorem modelThreeEnergies_eq_zero_of_notMem_tsupport
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d))
    (h : Point n → SmoothNormalSection A) (hH : ∀ p θ, H p θ = ((h p).val θ).val)
    {p : Point n} (ha : p ∉ tsupport a) (hb : p ∉ tsupport b) (h₀ : p ∉ tsupport H) :
    simonModelTranslationEnergyDensity A hs k a p = 0 ∧
      p.1^(k+1) * (∑ j, ‖dirDeriv (coordDir n j) b p‖^2) = 0 ∧
      simonModelHighEnergyDensity A hs k h p = 0 := by
  have hHp : H p = 0 := image_eq_zero_of_notMem_tsupport h₀
  have hs₀ : (fun q => (smoothLinkSobolev A hs 0 (h q)).val) =ᶠ[𝓝 p]
      (fun _ => (smoothLinkSobolev A hs 0 (h p)).val) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h₀] with q hq
    have he : h q = h p := by
      apply Subtype.ext
      funext θ
      apply Subtype.ext
      rw [← hH,← hH,hq,hHp]
      rfl
    rw [he]
  have hz (θ : Γ) : ((h p).val θ).val = 0 := by rw [← hH,hHp]; rfl
  simp [simonModelTranslationEnergyDensity,simonModelHighEnergyDensity,dirDeriv,
    fderiv_of_notMem_tsupport ℝ ha,fderiv_of_notMem_tsupport ℝ hb,hs₀.fderiv_eq,hz]

private theorem integral_modelDensity_eq_onCylinder {R : ℝ} (F : Point n → ℝ)
    (hF : ∀ p, R ≤ p.1 → F p = 0) :
    (∫ p in Ioi (0:ℝ) ×ˢ Metric.ball (0 : Vec n) R, F p) =
      ∫ p in Ioo (0:ℝ) R ×ˢ Metric.ball (0 : Vec n) R, F p := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_Ioi.prod Metric.isOpen_ball.measurableSet) (prod_mono Ioo_subset_Ioi_self Subset.rfl)
  intro p hp
  exact hF p (le_of_not_gt fun hlt => hp.2 ⟨⟨hp.1.1,hlt⟩,hp.1.2⟩)

/-- For compactly supported physical variations on the finite cylinder, the
second derivative of its relative area is the sum of the three mode energies
on that same cylinder. -/
theorem HasSimonGaugeModelGeometry.deriv_deriv_modelArea_three_modes_onCylinder
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hmin : is_minimal_spherical_link A) (hk : 2 ≤ k) (hkl : k = l+1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d))
    (h : Point n → SmoothNormalSection A) (hH : ∀ p θ, H p θ = ((h p).val θ).val)
    (hh : ∀ p, is_high_link_section A k (smoothLinkSobolev A hs 0 (h p)))
    (R : ℝ) (K : Set (Point n)) (hK : IsCompact K) (hKR : ∀ p ∈ K, p.1 ∈ Ioo 0 R)
    (hKa : tsupport a ⊆ K) (hKb : tsupport b ⊆ K) (hKH : tsupport H ⊆ K)
    (ha : Differentiable ℝ a) (hb : ContDiff ℝ 1 b) (hHd : Differentiable ℝ H)
    (hd : Differentiable ℝ (fun p => (smoothLinkSobolev A hs 0 (h p)).val))
    (hreg : SimonModelDisplacementRegularity A (simonModelSliceDisplacement v a b H))
    (hcell : ∀ p : Point n, 0 < p.1 → ∀ i : Fin A.count, IntegrableOn (fun x =>
      Real.sqrt (linkChartMetric (A.param i) x).det *
        simonModelDisplacedAreaHessian A (simonModelSliceDisplacement v a b H) p i x)
      (A.integrationCell i) (volume : Measure (Vec l)))
    (harea : IntegrableOn (simonWeightedDisplacedAreaHessian A k (simonModelSliceDisplacement v a b H)) (Ioi 0 ×ˢ Metric.ball 0 R))
    (hi : IntegrableOn (simonConeNormalIndexDensity A hs a b h) (Ioi 0 ×ˢ Metric.ball 0 R))
    (hat : IntegrableOn (simonModelTranslationEnergyDensity A hs k a) (Ioi 0 ×ˢ Metric.ball 0 R))
    (hhi : IntegrableOn (simonModelHighEnergyDensity A hs k h) (Ioi 0 ×ˢ Metric.ball 0 R))
    {I : Set ℝ} (ho : IsOpen I) (hz : 0 ∈ I) (hdom : ∀ i, DominatedAreaVariation
      (simonModelAreaCellMeasure A (Metric.ball 0 R) i) (simonModelAreaIncrement A k (simonModelSliceDisplacement v a b H) i) I) :
    deriv (deriv (simonModelAreaDifferenceOnCylinder A k R (simonModelSliceDisplacement v a b H))) 0 =
      (∫ p in Ioo (0:ℝ) R ×ˢ Metric.ball 0 R, simonModelTranslationEnergyDensity A hs k a p) +
      (∫ p in Ioo (0:ℝ) R ×ˢ Metric.ball 0 R, p.1^(k+1) * ∑ j, ‖dirDeriv (coordDir n j) b p‖^2) +
      ∫ p in Ioo (0:ℝ) R ×ˢ Metric.ball 0 R, simonModelHighEnergyDensity A hs k h p := by
  have hout {p : Point n} (hp : R ≤ p.1) : p ∉ K :=
    fun hm => (not_lt_of_ge hp) (hKR _ hm).2
  have hcut : simonModelAreaDifferenceOnCylinder A k R (simonModelSliceDisplacement v a b H) =
      simonModelAreaDifference A k (Metric.ball 0 R) (simonModelSliceDisplacement v a b H) := by
    funext t
    apply Finset.sum_congr rfl
    intro i _
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    rintro ⟨p,x⟩ hp
    have hn := hout (p := p) (le_of_not_gt hp)
    exact modelSliceAreaIncrement_eq_zero_of_notMem_tsupport a b H
      (fun hx => hn (hKa hx)) (fun hx => hn (hKb hx)) (fun hx => hn (hKH hx)) i t x
  have henergy (p : Point n) (hp : R ≤ p.1) :=
    modelThreeEnergies_eq_zero_of_notMem_tsupport hs a b H h hH
      (fun hx => hout hp (hKa hx)) (fun hx => hout hp (hKb hx)) (fun hx => hout hp (hKH hx))
  rw [hcut,hg.deriv_deriv_modelArea_three_modes hU h₀ hv hmin hk hkl a b H h hH hh ha hb
    (hK.of_isClosed_subset (isClosed_tsupport b) hKb) (fun _ hp => (hKR _ (hKb hp)).1)
    hHd hd (Metric.ball 0 R) hreg hcell harea hi hat hhi ho hz hdom,
    integral_modelDensity_eq_onCylinder _ (fun p hp => (henergy p hp).1),
    integral_modelDensity_eq_onCylinder _ (fun p hp => (henergy p hp).2.1),
    integral_modelDensity_eq_onCylinder _ (fun p hp => (henergy p hp).2.2)]

end
end Schauder.Analyticity
