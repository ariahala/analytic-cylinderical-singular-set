import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonModelAreaJacobiOnCylinder

/-! # Integrability of the three model energies for compact cylinder tests -/

namespace Schauder.Analyticity
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
noncomputable section

variable {l d n k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {U : Set (linkDegreeOneSubspace A k)}

omit [CompactSpace Γ] in
/-- The same dominating function used to differentiate twice also controls
the angular integral of the weighted second derivative. -/
theorem integrableOn_simonWeightedDisplacedAreaHessian_of_dominated (A : LinkAtlas l Γ)
    (D : ℝ → Point n → Γ → Vec d) (k : ℕ) (Ω : Set (Vec n)) {I : Set ℝ} (hz : 0 ∈ I)
    (hdom : ∀ i, DominatedAreaVariation (simonModelAreaCellMeasure A Ω i)
      (simonModelAreaIncrement A k D i) I) :
    IntegrableOn (simonWeightedDisplacedAreaHessian A k D) (Ioi 0 ×ˢ Ω) := by
  let μ := (volume : Measure (Point n)).restrict (Ioi (0:ℝ) ×ˢ Ω)
  let ν (i : Fin A.count) := (volume : Measure (Vec l)).restrict (A.integrationCell i)
  let F := simonModelAreaIncrement A k D
  let Q (i : Fin A.count) (z : Point n × Vec l) := deriv (deriv (fun t => F i t z)) 0
  have hQ (i : Fin A.count) : Integrable (Q i) (μ.prod (ν i)) := by
    obtain ⟨g,hg,hbd⟩ := (hdom i).second_bound
    exact hg.mono' ((hdom i).second_measurable 0 hz) (hbd.mono fun z h => h 0 hz)
  have hform (p : Point n) (i : Fin A.count) (x : Vec l) : Q i (p,x) =
      p.1^(k-1) * (Real.sqrt (linkChartMetric (A.param i) x).det * simonModelDisplacedAreaHessian A D p i x) := by
    simp only [Q,F,simonModelAreaIncrement,simonModelDisplacedAreaHessian,deriv_const_mul_field',
      deriv_const_mul_field,deriv_sub_const_fun]
  have hi := integrable_finsetSum' Finset.univ (fun i _ => (hQ i).integral_prod_left)
  apply hi.congr
  filter_upwards with p
  simp [hform,simonWeightedDisplacedAreaHessian,ν,Finset.mul_sum,integral_const_mul]

private theorem compact_integrable {f : Point n → ℝ} {K : Set (Point n)} (hK : IsCompact K)
    (hf : Continuous f) (hz : ∀ p ∉ K, f p = 0) : Integrable f volume :=
  hf.integrable_of_hasCompactSupport (hK.of_isClosed_subset (isClosed_tsupport f)
    (closure_minimal (fun p hp => by_contra fun hn => hp (hz p hn)) hK.isClosed))

omit [CompactSpace Γ] in
theorem integrable_simonModelTranslationEnergyDensity (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (k : ℕ) (a : Point n → Vec d) (ha : ContDiff ℝ 1 a) (hc : HasCompactSupport a) :
    Integrable (simonModelTranslationEnergyDensity A hs k a) volume := by
  have hd j : Continuous (dirDeriv (coordDir n j) a) :=
    (ha.continuous_fderiv one_ne_zero).clm_apply continuous_const
  apply compact_integrable hc.isCompact
  · unfold simonModelTranslationEnergyDensity
    exact (continuous_fst.pow (k-1)).mul (continuous_finsetSum Finset.univ fun j _ =>
      ((simonTranslationGramOperator A hs).continuous.comp (hd j)).inner (hd j))
  · intro p hp
    simp [simonModelTranslationEnergyDensity,dirDeriv,fderiv_of_notMem_tsupport ℝ hp]

private def degreeOneIndexDensity (k : ℕ) (b : Point n → linkDegreeOneSubspace A k) (p : Point n) : ℝ :=
  p.1^(k-1) * (‖b p + p.1 • dirDeriv (radialDir n) b p‖^2 + ((k:ℝ)-1)*‖b p‖^2 +
    ∑ i : Fin n, ‖p.1 • dirDeriv (tangentDir i) b p‖^2)

omit [CompactSpace Γ] in
private theorem integrable_degreeOneIndexDensity (b : Point n → linkDegreeOneSubspace A k)
    (hb : ContDiff ℝ 1 b) (hc : HasCompactSupport b) : Integrable (degreeOneIndexDensity k b) volume := by
  have hd u : Continuous (dirDeriv u b) :=
    (hb.continuous_fderiv one_ne_zero).clm_apply continuous_const
  apply compact_integrable hc.isCompact
  · unfold degreeOneIndexDensity
    exact (continuous_fst.pow (k-1)).mul
      ((((hb.continuous.add (continuous_fst.smul (hd (radialDir n)))).norm.pow 2).add
        ((continuous_const (y := (k:ℝ)-1)).mul (hb.continuous.norm.pow 2))).add
        (continuous_finsetSum Finset.univ fun i _ => (continuous_fst.smul (hd (tangentDir i))).norm.pow 2))
  · intro p hp
    simp [degreeOneIndexDensity,dirDeriv,fderiv_of_notMem_tsupport ℝ hp,image_eq_zero_of_notMem_tsupport hp]

open private simonConeNormalIndexDensity_sub from Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonModelNormalIndexEnergy

/-- The normal index and the high-mode energy are integrable once the varied
area has a dominated second derivative. The discrepancy is a compactly
supported first variation of the acceleration on the reference cone. -/
theorem HasSimonGaugeModelGeometry.integrableOn_compactTestIndices
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hmin : is_minimal_spherical_link A) (hk : 2 ≤ k) (hkl : k = l+1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d))
    (h : Point n → SmoothNormalSection A) (hH : ∀ p θ, H p θ = ((h p).val θ).val)
    (hh : ∀ p, is_high_link_section A k (smoothLinkSobolev A hs 0 (h p)))
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    (hHd : Differentiable ℝ H) (Ω : Set (Vec n)) (hΩ : MeasurableSet Ω)
    (hreg : SimonModelDisplacementRegularity A (simonModelSliceDisplacement v a b H))
    (hcell : ∀ p : Point n, 0 < p.1 → ∀ i : Fin A.count, IntegrableOn (fun x =>
      Real.sqrt (linkChartMetric (A.param i) x).det * simonModelDisplacedAreaHessian A
        (simonModelSliceDisplacement v a b H) p i x) (A.integrationCell i) (volume : Measure (Vec l)))
    {I : Set ℝ} (hz : 0 ∈ I) (hdom : ∀ i, DominatedAreaVariation (simonModelAreaCellMeasure A Ω i)
      (simonModelAreaIncrement A k (simonModelSliceDisplacement v a b H) i) I) :
    IntegrableOn (simonConeNormalIndexDensity A hs a b h) (Ioi 0 ×ˢ Ω) ∧
    IntegrableOn (simonModelHighEnergyDensity A hs k h) (Ioi 0 ×ˢ Ω) := by
  let D := simonModelSliceDisplacement v a b H
  let X := simonContinuousDisplacementAcceleration D hreg.acceleration_continuous
  let z : C(Γ,Vec d) := ⟨Subtype.val,continuous_subtype_val⟩
  let L := (innerSL ℝ (linkContinuousJetL A z)).comp (linkContinuousJetL A)
  have hL (f : C(Γ,Vec d)) : L f = ∫ θ : Γ, ⟪θ.val,f θ⟫_ℝ ∂A.riemannianVolume :=
    inner_linkContinuousJetL A z f
  let G (p : Point n) := p.1^l * L (dirDeriv (radialDir n) X p) + p.1^(l-1) * ((l:ℝ) * L (X p))
  have hX : ContDiff ℝ 1 X := hreg.acceleration_base
  have hG : Integrable G volume := by
    apply compact_integrable hreg.acceleration_compact.isCompact
    · exact ((continuous_fst.pow _).mul (L.continuous.comp
        ((hX.continuous_fderiv one_ne_zero).clm_apply continuous_const))).add
        ((continuous_fst.pow _).mul (continuous_const.mul (L.continuous.comp hX.continuous)))
    · intro p hp
      change p ∉ tsupport X at hp
      simp [G,dirDeriv,fderiv_of_notMem_tsupport ℝ hp,image_eq_zero_of_notMem_tsupport hp]
  have hcorr (p : Point n) (hp : 0 < p.1) : simonWeightedDisplacedAreaHessian A k D p -
      simonConeNormalIndexDensity A hs a b h p = G p := by
    obtain ⟨r,y⟩ := p
    have ht := hg.weightedDisplacedAreaHessian_sub_normalIndex hU h₀ hv hmin hk hkl a b H h hH hh
      (ha.differentiable one_ne_zero) hb hHd hreg hcell r y hp
    dsimp only at ht
    rw [ht,modelLink_integral_frame_acceleration A hmin hs _ (hreg.acceleration_angular (r,y))]
    have hd (θ : Γ) : deriv (fun s => X (s,y) θ) r = dirDeriv (radialDir n) X (r,y) θ := by
      let ev := (ContinuousMap.evalCLM ℝ θ : C(Γ,Vec d) →L[ℝ] Vec d)
      exact ((ev.hasFDerivAt.comp (r,y) (hX.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt
        r ((hasDerivAt_id r).prodMk (hasDerivAt_const r y))).deriv
    change r^l * (∫ θ : Γ, ⟪θ.val,deriv (fun s => X (s,y) θ) r⟫_ℝ ∂A.riemannianVolume) + _ = _
    simp only [hd,G,hL]
    rfl
  have hin := integrableOn_simonWeightedDisplacedAreaHessian_of_dominated A D k Ω hz hdom
  have hm := ae_restrict_mem (μ := (volume : Measure (Point n))) ((measurableSet_Ioi (a := (0:ℝ))).prod hΩ)
  have hi : IntegrableOn (simonConeNormalIndexDensity A hs a b h) (Ioi 0 ×ˢ Ω) := by
    apply (hin.sub hG.restrict).congr
    filter_upwards [hm] with p hp
    change simonWeightedDisplacedAreaHessian A k D p - G p = simonConeNormalIndexDensity A hs a b h p
    linarith [hcorr p hp.1]
  have he : (fun p => (smoothLinkSobolev A hs 0 (h p)).val) = (linkContinuousJetL A) ∘ H :=
    funext fun p => (linkContinuousJetL_eq_smoothLinkSobolev A hs (h p) (H p) (hH p)).symm
  have hjet : Differentiable ℝ (fun p => (smoothLinkSobolev A hs 0 (h p)).val) := by
    rw [he]; exact (linkContinuousJetL A).differentiable.comp hHd
  refine ⟨hi,?_⟩
  have ht := integrable_simonModelTranslationEnergyDensity A hs k a ha hca
  have hb' := integrable_degreeOneIndexDensity b hb hcb
  apply ((hi.sub ht.restrict).sub hb'.restrict).congr
  filter_upwards [hm] with p hp
  have heq := simonConeNormalIndexDensity_sub A hs hmin hk a b h hh hp.1
    (ha.differentiable one_ne_zero p) (hb.differentiable one_ne_zero p) (hjet p)
  rw [simonTranslationHighIndexDensity_eq] at heq
  change _ - _ - degreeOneIndexDensity k b p = _
  unfold degreeOneIndexDensity
  linarith

end
end Schauder.Analyticity
