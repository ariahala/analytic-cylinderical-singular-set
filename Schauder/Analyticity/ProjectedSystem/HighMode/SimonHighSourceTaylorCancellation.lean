import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceCylinder
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceLinearization
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceIdentityCutoff

/-! # The amplitude Taylor remainder of the signed high source -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff InnerProductSpace Topology

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {U : Set (linkDegreeOneSubspace A k)} {K : Set (Point n)}

omit [CompactSpace Γ] in
private theorem simonJacobiFixedField_smulHeight (h : Point n → SmoothNormalSection A) (t : ℝ) :
    (simonJacobiFixedField A ∘ fun q =>
      simonTestHeightCombination A (SimonCompactJacobiTest.zeroSection A) (h q) t) =
      t • (simonJacobiFixedField A ∘ h) := by
  funext q
  apply ContinuousMap.ext
  intro θ
  change (0 : Vec d) + t • ((h q).val θ).val = t • ((h q).val θ).val
  exact zero_add _

omit [CompactSpace Γ] in
private theorem highPhysicalTestedBalance_congr_germ (D : AnnularChartCover A) (hkl : k = l + 1)
    {a a' : Point n → Vec d} {b b' : Point n → linkDegreeOneSubspace A k}
    {H H' : Point n → C(Γ, Vec d)} {p : Point n}
    (ha : a =ᶠ[𝓝 p] a') (hb : b =ᶠ[𝓝 p] b') (hH : H =ᶠ[𝓝 p] H')
    (η : C(Γ, Vec d)) :
    simonPhysicalTestedBalance A D v hkl a b H 0 0 η p =
      simonPhysicalTestedBalance A D v hkl a' b' H' 0 0 η p := by
  have hCoeff (j : Fin ((n + 1) + 1)) :
      simonPhysicalAmplitudeCoefficient A D v hkl a b H 0 0 η j =ᶠ[𝓝 p]
        simonPhysicalAmplitudeCoefficient A D v hkl a' b' H' 0 0 η j := by
    filter_upwards [ha.eventually_nhds, hb.eventually_nhds, hH.eventually_nhds] with q haq hbq hHq
    change a =ᶠ[𝓝 q] a' at haq
    change b =ᶠ[𝓝 q] b' at hbq
    change H =ᶠ[𝓝 q] H' at hHq
    have hjet (i : Fin A.count) (x : Vec l) :
        simonPhysicalFieldJet A a b H q i x = simonPhysicalFieldJet A a' b' H' q i x := by
      have he : (fun y => H y (A.param i x)) =ᶠ[𝓝 q] fun y => H' y (A.param i x) :=
        hHq.mono fun y hy => congrArg (fun f : C(Γ, Vec d) => f (A.param i x)) hy
      simp only [simonPhysicalFieldJet, haq.fderiv_eq, hbq.fderiv_eq, hbq.eq_of_nhds,
        hHq.eq_of_nhds, he.fderiv_eq]
    simp only [simonPhysicalAmplitudeCoefficient, simonPhysicalAmplitudeChartCoefficient, hjet]
  simp only [simonPhysicalTestedBalance, dirDeriv, (hCoeff _).fderiv_eq, (hCoeff 0).eq_of_nhds]

omit [CompactSpace Γ] in
private theorem simonScaledHighJacobi_congr_germ {h h' : Point n → SmoothNormalSection A}
    {p : Point n} (hh : h =ᶠ[𝓝 p] h') :
    simonScaledHighJacobi A hs k h p = simonScaledHighJacobi A hs k h' p := by
  let H (u : Point n → SmoothNormalSection A) (q : Point n) := (smoothLinkSobolev A hs 0 (u q)).val
  have hH : H h =ᶠ[𝓝 p] H h' := hh.mono fun q he => congrArg
    (fun z : SmoothNormalSection A => (smoothLinkSobolev A hs 0 z).val) he
  have hD (e : Point n) : dirDeriv e (H h) =ᶠ[𝓝 p] dirDeriv e (H h') :=
    hH.fderiv.mono fun _ he => congrArg (fun L : Point n →L[ℝ] LinkJetL2 A 0 => L e) he
  have hDD (e : Point n) : dirDeriv e (dirDeriv e (H h)) p = dirDeriv e (dirDeriv e (H h')) p :=
    congrArg (fun L : Point n →L[ℝ] LinkJetL2 A 0 => L e) (hD e).fderiv_eq
  unfold simonScaledHighJacobi
  change p.1 • (translationOp k (H h) p - _) = p.1 • (translationOp k (H h') p - _)
  simp only [translationOp, hDD, (hD (radialDir n)).eq_of_nhds, hh.eq_of_nhds]

omit [CompactSpace Γ] in
private theorem highEulerAmplitude_zero
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (D : AnnularChartCover A) (chart : NormalizedLinkChart A k) (hkl : k = l + 1)
    (p : Point n) (hp : 0 < p.1) (η : SmoothNormalSection A) :
    simonPhysicalTestedBalance A D v hkl (0 : Point n → Vec d) (0 : Point n → linkDegreeOneSubspace A k)
      (0 : Point n → C(Γ, Vec d)) 0 0 (simonJacobiFixedField A η) p / p.1 ^ (k - 2) = 0 := by
  let z : chart.domain := ⟨0, chart.zero_mem⟩
  have h₀v : v z.val = (chart.height z).val := hv.trans chart.height_zero.symm
  have he := hg.highTestedBalance_constantCylinder hU D hkl 0 z.val h₀ (chart.height z)
    (chart.minimal z) h₀v η p hp
  exact (congrArg (· / p.1 ^ (k - 2)) he).trans (zero_div _)

/-- On every smooth compact admissible variation, the signed high source is
the negative amplitude Taylor remainder of the scaled Euler balance. -/
theorem HasSimonGaugeModelGeometry.highSourceTested_eq_neg_eulerTaylorRemainder_compact
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hmin : is_minimal_spherical_link A) (hk : 2 ≤ k) (hkl : k = l + 1) (R : ℝ)
    (hK : IsCompact K) (hKR : K ⊆ Ioo 0 R ×ˢ ball 0 R) (D : AnnularChartCover A)
    (chart : NormalizedLinkChart A k) (u : SimonCompactJacobiTest A hs k K) (η : SmoothNormalSection A)
    (hη : is_high_link_section A k (smoothLinkSobolev A hs 0 η))
    (p : Point n) (hp : p ∈ Ioo (0 : ℝ) R ×ˢ ball (0 : Vec n) R) :
    let E (t : ℝ) := simonHighEulerTested A D v hkl (t • u.translation) (t • u.label)
      (fun q => simonTestHeightCombination A (SimonCompactJacobiTest.zeroSection A) (u.height q) t) p η
    simonHighSourceTested A hs D v hkl u.translation u.label u.height p η =
      -(E 1 - E 0 - deriv E 0) := by
  intro E
  have hE (t : ℝ) : E t = simonPhysicalTestedBalance A D v hkl
      (t • u.translation) (t • u.label) (t • u.field) 0 0
      (simonJacobiFixedField A η) p / p.1 ^ (k - 2) := by
    dsimp only [E, simonHighEulerTested]
    rw [simonJacobiFixedField_smulHeight]
    rfl
  have hzero : E 0 = 0 := by
    have hzeroField : (0 : ℝ) • u.field = 0 := by
      funext q
      apply ContinuousMap.ext
      intro θ
      change (0 : ℝ) • u.field q θ = 0
      exact zero_smul _ _
    rw [hE, hzeroField, zero_smul, zero_smul]
    exact highEulerAmplitude_zero hg hU h₀ hv D chart hkl p hp.1.1 η
  have hone : E 1 = simonHighEulerTested A D v hkl u.translation u.label u.height p η := by
    rw [hE, one_smul, one_smul, one_smul]
    rfl
  have hD := (hg.hasDerivAt_scaledPhysicalBalances hU h₀ hv hmin hk hkl R hK hKR D u 0 0 η hη p hp).2.2
  have hder : deriv E 0 =
      ⟪simonScaledHighJacobi A hs k u.height p, (smoothLinkSobolev A hs 0 η).val⟫_ℝ :=
    (hD.congr_of_eventuallyEq (Eventually.of_forall hE)).deriv
  rw [simonHighSourceTested, hzero, hone, hder]
  ring

private theorem exists_simonCompactJacobiTest_heightGerm {Ω : Set (Point n)} (hΩ : IsOpen Ω)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ, Vec d)) (height : Point n → SmoothNormalSection A)
    (ha : ContDiffOn ℝ ∞ a Ω) (hb : ContDiffOn ℝ ∞ b Ω)
    (hH : ∀ i, ContDiffOn ℝ ∞ (fun z : Point n × Vec l => H z.1 (A.param i z.2))
      (Ω ×ˢ (A.param i).source))
    (hrep : ∀ q ∈ Ω, ∀ θ, ((height q).val θ).val = H q θ)
    (hhigh : ∀ q ∈ Ω, is_high_link_section A k (smoothLinkSobolev A hs 0 (height q)))
    {p : Point n} (hp : p ∈ Ω) :
    ∃ K : Set (Point n), IsCompact K ∧ K ⊆ Ω ∧ ∃ u : SimonCompactJacobiTest A hs k K,
      u.translation =ᶠ[𝓝 p] a ∧ u.label =ᶠ[𝓝 p] b ∧ u.field =ᶠ[𝓝 p] H ∧ u.height =ᶠ[𝓝 p] height := by
  obtain ⟨K, hK, hKΩ, u, hau, hbu, hHu⟩ :=
    exists_simonCompactJacobiTest_germ hΩ a b H height ha hb hH hrep hhigh hp
  refine ⟨K, hK, hKΩ, u, hau, hbu, hHu, ?_⟩
  filter_upwards [hHu, hΩ.mem_nhds hp] with q he hq
  apply Subtype.ext
  funext θ
  apply Subtype.ext
  exact (congrArg (fun f : C(Γ, Vec d) => f θ) he).trans (hrep q hq θ).symm

/-- The high scaled Jacobi term of a smooth admissible trial has a geometric
high value jet at every interior base point. -/
theorem simonScaledHighJacobi_mem_of_smooth_local (hmin : is_minimal_spherical_link A)
    {Ω : Set (Point n)} (hΩ : IsOpen Ω)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ, Vec d)) (height : Point n → SmoothNormalSection A)
    (ha : ContDiffOn ℝ ∞ a Ω) (hb : ContDiffOn ℝ ∞ b Ω)
    (hH : ∀ i, ContDiffOn ℝ ∞ (fun z : Point n × Vec l => H z.1 (A.param i z.2))
      (Ω ×ˢ (A.param i).source))
    (hrep : ∀ q ∈ Ω, ∀ θ, ((height q).val θ).val = H q θ)
    (hhigh : ∀ q ∈ Ω, is_high_link_section A k (smoothLinkSobolev A hs 0 (height q)))
    {p : Point n} (hp : p ∈ Ω) : simonScaledHighJacobi A hs k height p ∈ simonHighL2Space A k := by
  obtain ⟨_, _, _, u, _, _, _, hheight⟩ :=
    exists_simonCompactJacobiTest_heightGerm hΩ a b H height ha hb hH hrep hhigh hp
  rw [← simonScaledHighJacobi_congr_germ (hs := hs) (k := k) hheight]
  exact (simonHighL2Space A k).smul_mem _ (simonCompactJacobiTest_highOperator_mem hmin u p)

/-- The amplitude Taylor identity is local in the base variables. Smooth
admissible triples need only be smooth near the test point. -/
theorem HasSimonGaugeModelGeometry.highSourceTested_eq_neg_eulerTaylorRemainder
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hmin : is_minimal_spherical_link A) (hk : 2 ≤ k) (hkl : k = l + 1)
    (D : AnnularChartCover A) (chart : NormalizedLinkChart A k) {Ω : Set (Point n)} (hΩ : IsOpen Ω)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ, Vec d)) (height : Point n → SmoothNormalSection A)
    (ha : ContDiffOn ℝ ∞ a Ω) (hb : ContDiffOn ℝ ∞ b Ω)
    (hH : ∀ i, ContDiffOn ℝ ∞ (fun z : Point n × Vec l => H z.1 (A.param i z.2))
      (Ω ×ˢ (A.param i).source))
    (hrep : ∀ q ∈ Ω, ∀ θ, ((height q).val θ).val = H q θ)
    (hhigh : ∀ q ∈ Ω, is_high_link_section A k (smoothLinkSobolev A hs 0 (height q)))
    (η : SmoothNormalSection A) (hη : is_high_link_section A k (smoothLinkSobolev A hs 0 η))
    {p : Point n} (hp : p ∈ Ω) (hr : 0 < p.1) :
    let E (t : ℝ) := simonPhysicalTestedBalance A D v hkl (t • a) (t • b) (t • H) 0 0
      (simonJacobiFixedField A η) p / p.1 ^ (k - 2)
    simonHighSourceTested A hs D v hkl a b height p η = -(E 1 - E 0 - deriv E 0) := by
  intro E
  let R := max p.1 ‖p.2‖ + 1
  let B := Ioo (0 : ℝ) R ×ˢ ball (0 : Vec n) R
  have hpB : p ∈ B := by
    refine ⟨⟨hr, lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)⟩, mem_ball_zero_iff.mpr ?_⟩
    exact lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have hsub : Ω ∩ B ⊆ Ω := inter_subset_left
  obtain ⟨K, hK, hKB, u, hau, hbu, hHu, hheight⟩ := exists_simonCompactJacobiTest_heightGerm
    (hΩ.inter (isOpen_Ioo.prod isOpen_ball)) a b H height (ha.mono hsub) (hb.mono hsub)
    (fun i => (hH i).mono (Set.prod_mono hsub Subset.rfl))
    (fun q hq => hrep q hq.1) (fun q hq => hhigh q hq.1) (p := p) ⟨hp, hpB⟩
  have hfield : (simonJacobiFixedField A ∘ height) =ᶠ[𝓝 p] H := by
    filter_upwards [hΩ.mem_nhds hp] with q hq
    exact ContinuousMap.ext (hrep q hq)
  have hmodel := simonScaledHighJacobi_congr_germ (hs := hs) (k := k) hheight
  have hbalance (t : ℝ) : simonHighEulerTested A D v hkl (t • u.translation) (t • u.label)
      (fun q => simonTestHeightCombination A (SimonCompactJacobiTest.zeroSection A) (u.height q) t)
      p η = E t := by
    unfold simonHighEulerTested E
    rw [simonJacobiFixedField_smulHeight]
    exact congrArg (· / p.1 ^ (k - 2)) (highPhysicalTestedBalance_congr_germ D hkl
      (hau.mono fun _ he => congrArg (t • ·) he) (hbu.mono fun _ he => congrArg (t • ·) he)
      (hHu.mono fun _ he => congrArg (t • ·) he) (simonJacobiFixedField A η))
  have hbal := funext hbalance
  have hL := hg.highSourceTested_eq_neg_eulerTaylorRemainder_compact hU h₀ hv hmin hk hkl R
    hK (hKB.trans inter_subset_right) D chart u η hη p hpB
  dsimp only at hL
  rw [hbal, hbalance 1, hbalance 0] at hL
  have hEuler : simonHighEulerTested A D v hkl u.translation u.label u.height p η =
      simonHighEulerTested A D v hkl a b height p η := by
    exact congrArg (· / p.1 ^ (k - 2)) (highPhysicalTestedBalance_congr_germ D hkl
      hau hbu (hHu.trans hfield.symm) (simonJacobiFixedField A η))
  unfold simonHighSourceTested at hL ⊢
  rwa [hmodel, hEuler] at hL

end
end Schauder.Analyticity
