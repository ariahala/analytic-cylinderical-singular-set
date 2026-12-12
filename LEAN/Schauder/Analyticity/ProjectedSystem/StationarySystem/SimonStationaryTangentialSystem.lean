import Schauder.Analyticity.ProjectedSystem.StationarySystem.SimonStationaryUnitHighEquation
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedSourceNorm
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationRemainderSystem

/-! # The fixed-domain system for the joint physical source of a stationary slice -/

namespace Schauder.Analyticity

open Filter Metric Module Set
open scoped ENNReal NNReal Topology

noncomputable section

set_option synthInstance.maxSize 1024
set_option maxRecDepth 2000
set_option maxHeartbeats 2400000
set_option cleanup.letToHave false

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ} {chart : NormalizedLinkChart A k}
  {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
  {bounds : ℕ → ℝ → ℝ} {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
  {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ (linkDegreeOneSubspace A k)}
  {P : SimonPhysicalSlice chart hs M Φ b v bounds σ τ ε R C Cs q}
  {D : AnnularChartCover A} {J L : ℝ}

/-- The stationary equations on the canonical unit fields, for any representative
of the joint physical source on the open cylinder. A finite translation anchor
allows the weak identities to test across the spine. -/
theorem SimonPhysicalSlice.EmbeddedRegularSlice.unitMinimalLinearSystem_of_physicalMixedSource
    (E : P.EmbeddedRegularSlice D J L) (hg : HasSimonGaugeModelGeometry A hs k n U v)
    (hU : IsOpen U) (hk : k = l+1) (hl : 0 < l) (hc : is_minimal_cone_link A)
    (hM : IsMultiplicityOneStationary (k+n) M) (hτ : 0 < τ)
    (hb : ∀ c : SimonAnnularCenter n τ, (P.gauge c.val).2 ∈ U)
    (hs₂ : 2 ≤ s) (hm : (finrank ℝ (Vec l) : ℝ)/2+2 < (s : ℝ))
    (T : SimonWeakTranslationTrial A k n s 1)
    (ha : T.center = P.unitCenter) (hbT : T.label = P.unitLabel)
    (hPhysical : EqOn (T.physicalHeight hs hm)
      (fun p => (τ/16)⁻¹ • P.height (spineRescale 0 (τ/16) p)) (cylinder n 1))
    {α : ℝ≥0} (hX : T.mixedSeminorm α < ⊤) (hAnchor : cylSup 1 T.center < ⊤)
    (f : Point n → SimonMixedSourceRange A k s)
    (hSource : ∀ p ∈ cylinder n 1, T.IsPhysicalMixedSource hs D v hk hl hc hm p (f p))
    (hY : cylMinimalYOn A k α 1 (cylinder n 1) (fun p => (f p).1.val)
      (fun p => (f p).2.1) (fun p => (f p).2.2) < ⊤) :
    MinimalLinearSystemOn A k 1 T.height (fun p => (f p).1.val)
      T.center (fun p => (f p).2.1) T.label (fun p => (f p).2.2) := by
  let ρ := τ / 16
  let S := spineRescale (0 : Vec n) ρ
  have hρ : 0 < ρ := div_pos hτ (by norm_num)
  have hCenter {p : Point n} (hp : p ∈ cylinder n 1) :
      S p ∈ Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ := by
    have h : S p ∈ cylinder n ρ := mapsTo_spineRescale_cylinder 0 hρ (by simp) hp
    exact ⟨h.1, ball_subset_ball (by dsimp only [ρ]; linarith only [hτ]) h.2⟩
  have hGerm {p : Point n} (hp : p ∈ cylinder n 1) :
      T.physicalHeight hs hm =ᶠ[𝓝 p] (fun y => ρ⁻¹ • P.height (S y)) :=
    Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_ball).mem_nhds hp) hPhysical
  have hBalance {p : Point n} (hp : p ∈ cylinder n 1) (w : Vec d)
      (u : linkDegreeOneSubspace A k) :
      ρ^(k-1) * simonPhysicalTestedBalance A D v hk T.center T.label (T.physicalHeight hs hm)
        w u 0 p =
      simonPhysicalTestedBalance A D v hk (fun y => (P.gauge y).1) (fun y => (P.gauge y).2)
        P.height (ρ • w) u 0 (S p) := by
    rw [simonPhysicalTestedBalance_congr_germ D hk (Filter.EventuallyEq.rfl)
      (Filter.EventuallyEq.rfl) (hGerm hp) w u 0, ha, hbT]
    exact simonPhysicalTestedBalance_spineRescale_low A D v hk
      (fun y => (P.gauge y).1) (fun y => (P.gauge y).2) P.height 0 hρ.ne' w u p
  have hEq₀ (p : Point n) (hp : p ∈ cylinder n 1) :
      translationOp k T.center p = p.1⁻¹ • (f p).2.1 := by
    have hTest (w : Vec d) : simonPhysicalTestedBalance A D v hk T.center T.label
        (T.physicalHeight hs hm) w 0 0 p = 0 := by
      let c : SimonAnnularCenter n τ := ⟨S p, hCenter hp⟩
      have hz := E.physicalTestedTranslationBalance_eq_scaled_intrinsicTranslationCurrent
        hk hl hU hg hb c (ρ • w)
      rw [E.scaled_intrinsicTranslationCurrent_eq_zero hM hk (ρ • w) hU hg c (hb c)] at hz
      have hphys := (div_eq_iff (pow_ne_zero _ c.property.1.1.ne')).mp hz
      exact (mul_eq_zero.mp ((hBalance hp w 0).trans (hphys.trans (zero_mul _)))).resolve_left
        (pow_ne_zero _ hρ.ne')
    rw [congrArg Prod.fst (hSource p hp).2]
    simp only [simonTranslationSource, hTest, zero_div, simonJacobiCurrentVector,
      zero_smul, Finset.sum_const_zero, map_zero, sub_zero, inv_smul_smul₀ hp.1.1.ne']
  have hEq₁ (p : Point n) (hp : p ∈ cylinder n 1) :
      degreeOneOp k T.label p = (p.1^2)⁻¹ • (f p).2.2 := by
    have hTest (u : linkDegreeOneSubspace A k) : simonPhysicalTestedBalance A D v hk
        T.center T.label (T.physicalHeight hs hm) 0 u 0 p = 0 := by
      let c : SimonAnnularCenter n τ := ⟨S p, hCenter hp⟩
      have hz := E.physicalTestedDegreeOneBalance_eq_scaled_intrinsicDegreeOneBalance
        hk hU hg hb c u
      rw [E.scaled_intrinsicDegreeOneCurrent_eq_source hM hk hU hg hb c u, sub_self] at hz
      have hphys := (div_eq_iff (pow_ne_zero _ c.property.1.1.ne')).mp hz
      have hd := hBalance hp 0 u
      rw [smul_zero] at hd
      exact (mul_eq_zero.mp (hd.trans (hphys.trans (zero_mul _)))).resolve_left (pow_ne_zero _ hρ.ne')
    rw [congrArg Prod.snd (hSource p hp).2]
    simp only [simonDegreeOneSource, simonDegreeOneEuler, simonJacobiCurrentVector,
      hTest, zero_div, zero_smul, Finset.sum_const_zero, sub_zero,
      inv_smul_smul₀ (pow_ne_zero 2 hp.1.1.ne')]
  obtain ⟨hWeak₀, hWeak₁⟩ := lowMode_weak_of_cylMinimalXYOn A (by omega : 2 ≤ k) α
    hX hY hAnchor T.contDiffOn_center T.contDiffOn_label hEq₀ hEq₁
  have hTerms := cylMinimalXOn_summands_le A k α 1
    (show cylMinimalXOn A k α 1 (cylinder n 1) T.height T.center T.label
      T.angularGradient T.mixedHessian T.angularHessian ≤ T.mixedSeminorm α from le_rfl)
  refine ⟨fun p hp => ⟨T.high p hp, (mem_simonPhysicalHighSobolevSpace_iff A _).mp (f p).1.property⟩,
    T.contDiffOn_divided, cylSup_lt_top_of_cylHolder_lt_top (hTerms.1.trans_lt hX),
    T.contDiffOn_center, hAnchor,
    T.contDiffOn_label, cylSup_lt_top_of_cylHolder_lt_top (hTerms.2.2.2.2.2.1.trans_lt hX),
    ?_, hEq₀, hEq₁, hWeak₀, hWeak₁⟩
  intro p hp
  apply T.exists_highJacobiLift_of_stationary hs D v hk hm hs₂ hc.1 hp (hSource p hp).1
  intro η hη
  let c : SimonAnnularCenter n τ := ⟨S p, hCenter hp⟩
  have hd : ρ^(k-2) * simonPhysicalTestedBalance A D v hk
      T.center T.label (T.physicalHeight hs hm) 0 0 (simonJacobiFixedField A η) p = 0 := by
    rw [simonPhysicalTestedBalance_congr_germ D hk (Filter.EventuallyEq.rfl)
      (Filter.EventuallyEq.rfl) (hGerm hp) 0 0 (simonJacobiFixedField A η), ha, hbT]
    exact (simonPhysicalTestedBalance_spineRescale_high A D v hk (by omega)
      (fun y => (P.gauge y).1) (fun y => (P.gauge y).2) P.height 0 hρ.ne'
      (simonJacobiFixedField A η) p).trans
        (E.physicalTestedHighHeightBalance_eq_zero hM hk hU hg hb η hη c)
  have hz := (mul_eq_zero.mp hd).resolve_left (pow_ne_zero _ hρ.ne')
  simp only [SimonWeakTranslationTrial.highEulerTested, hz, zero_div]

end
end Schauder.Analyticity
