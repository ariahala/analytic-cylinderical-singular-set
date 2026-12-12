import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonData
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilySimonChartIdentification

/-! # Lemma 3.1 in Simon's cylindrical theorem

Simon's estimate for the normalized label places the whole spine ball in the
overlap of the two charts once the excess threshold is chosen. Equality of the
physical heights at that label identifies the tangent and annular comparison
on their original domains.
-/

namespace Schauder.Analyticity

open Set Metric
open scoped NNReal ContDiff Topology

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- On Simon's spine ball the original witness label belongs to the analytic
family's domain, and evaluating the family there gives the witness height. -/
structure SimonLinkFamilyAgreement (chart : NormalizedLinkChart A k)
    (U : Set ↥(linkDegreeOneSubspace A k))
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ)
    (b : Vec n → chart.domain) (τS : ℝ) : Prop where
  parameter_mem : ∀ y ∈ ball 0 (2 * τS), (b y).val ∈ U
  height_eq : ∀ y ∈ ball 0 (2 * τS), (chart.height (b y)).val = v (b y).val

variable {chart : NormalizedLinkChart A k} {M : VarifoldMeasure (d + n)}
  {Φ : Vec n → Vec d} {b : Vec n → chart.domain} {σ τS L ε : ℝ}
  {bound : ℕ → ℝ → ℝ} {U : Set ↥(linkDegreeOneSubspace A k)}
  {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}

/-- Rewriting the centered cylinder preserves its tilt and its point in the
spine. This identity also rewrites the cylinder in Simon's excess bound. -/
theorem SimonLinkFamilyAgreement.cylinderAt_eq (ha : SimonLinkFamilyAgreement chart U v b τS)
    (Φ : Vec n → Vec d) {y : Vec n} (hy : y ∈ ball 0 (2 * τS)) :
    cylinderAt chart Φ b y = (splitCoords d n) ⁻¹' centeredCylinder (fderiv ℝ Φ y) (v (b y).val) := by
  rw [cylinderAt, ha.height_eq y hy]

/-- The tangent cylinder on the full doubled ball uses the Lemma 3.1 height
at the witness label and the original derivative of the spine graph. -/
theorem SimonLinkFamilyAgreement.tangent_unique (ha : SimonLinkFamilyAgreement chart U v b τS)
    (h : SimonData chart M Φ b σ τS L ε bound) {y : Vec n} (hy : y ∈ ball 0 (2 * τS)) :
    tangents (k + n) M ((splitCoords d n).symm (Φ y, y)) =
      {surfaceVarifold (k + n) ((splitCoords d n) ⁻¹' centeredCylinder (fderiv ℝ Φ y) (v (b y).val))} := by
  simpa only [ha.cylinderAt_eq Φ hy] using h.tangent_unique y hy

/-- The same annular comparisons work in the analytic family's directions,
with Simon's original centers, scales, constants and labels. -/
theorem SimonLinkFamilyAgreement.annular (ha : SimonLinkFamilyAgreement chart U v b τS)
    (h : SimonData chart M Φ b σ τS L ε bound) :
    AnnularComparison A (fun q => linkDirection (v q)) (fun y => (b y).val)
      (fun y x => inverseSpineRotation (fderiv ℝ Φ y) (x - (Φ y, y)))
      (splitCoords d n '' (weight M).support)
      (splitCoords d n '' regularSet (k + n) (weight M).support) τS ε σ bound := by
  intro y hy ρ hρ hρτ
  have hy₂ : y ∈ ball 0 (2 * τS) := by
    have hτ : 0 < τS := lt_of_le_of_lt dist_nonneg (mem_ball.mp hy)
    exact ball_subset_ball (by linarith : τS ≤ 2 * τS) hy
  simpa only [sphericalNormalFiber, linkVelocities, ha.height_eq y hy₂] using h.annular y hy ρ hρ hρτ

/-- Simon's label bound at the origin, obtained by projecting the joint
tilt and label estimate to its second component. -/
theorem SimonData.norm_linkParameter_le (h : SimonData chart M Φ b σ τS L ε bound)
    (hτ : 0 < τS) {y : Vec n} (hy : y ∈ ball 0 (2 * τS)) :
    ‖(b y).val‖ ≤ L * ε * ‖y‖ ^ σ := by
  have hp := h.parameters_holder y hy 0 (mem_ball_self (by linarith : 0 < 2 * τS))
  have hb := (norm_snd_le ((fderiv ℝ Φ y, (b y).val) - (fderiv ℝ Φ 0, (b 0).val))).trans hp
  simpa only [Prod.snd_sub, h.link_zero, sub_zero, dist_zero_right] using hb

/-- Transfer a chosen physical family to every small Simon witness for this
chart. This form keeps any additional geometric or analytic properties of the
chosen family available to the caller. -/
theorem NormalizedLinkChart.exists_simonLinkFamilyAgreement_of_local_eq
    (chart : NormalizedLinkChart A k) {O U : Set ↥(linkDegreeOneSubspace A k)}
    {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}
    (hO : O ∈ 𝓝 (0 : ↥(linkDegreeOneSubspace A k))) (hU : O ⊆ U)
    (hmatch : ∀ q : chart.domain, q.val ∈ O → (chart.height q).val = v q.val)
    (L : ℝ) (hL : 0 < L) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (n : ℕ) (σ τS ε : ℝ) (bound : ℕ → ℝ → ℝ)
      (M : VarifoldMeasure (d + n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
      0 ≤ σ → 0 < τS → 2 * τS ≤ 1 → 0 ≤ ε → ε ≤ ε₀ →
      SimonData chart M Φ b σ τS L ε bound → SimonLinkFamilyAgreement chart U v b τS := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hO
  refine ⟨r / (2 * L), div_pos hr (by positivity), ?_⟩
  intro n σ τS ε bound M Φ b hσ hτ hτ₁ hε hε₀ h
  have hsmall : L * ε < r := by
    have he := (le_div_iff₀ (by positivity : 0 < 2 * L)).mp hε₀
    linarith only [he, hr]
  have hmem (y : Vec n) (hy : y ∈ ball 0 (2 * τS)) : (b y).val ∈ O := by
    apply hball
    rw [mem_ball, dist_zero_right]
    have hy₁ : ‖y‖ ≤ 1 := (mem_ball_zero_iff.mp hy).le.trans hτ₁
    exact lt_of_le_of_lt ((h.norm_linkParameter_le hτ hy).trans
      (mul_le_of_le_one_right (mul_nonneg hL.le hε) (Real.rpow_le_one (norm_nonneg _) hy₁ hσ))) hsmall
  exact ⟨fun y hy => hU (hmem y hy), fun y hy => hmatch (b y) (hmem y hy)⟩

set_option cleanup.letToHave false in
set_option maxHeartbeats 1400000 in
/-- The Lemma 3.1 family agrees with every supplied Simon witness at its
original degree-one label, on the entire ball of radius `2 * τS`. After the
chart and Simon constant are fixed, one excess threshold works for every
surface, witness, and admissible radius and exponent. -/
theorem exists_analytic_minimalLinkFamily_agreeing_with_simonData
    {α : ℝ≥0} (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l + 1) (hmin : is_minimal_spherical_link A)
    (hα : 0 < α) (hα₁ : α < 1) (hint : DegreeOneIntegrable A k) :
    let E := ↥(linkDegreeOneSubspace A k)
    ∃ (V : E → linkNormalHolderHeightSpace C α) (ρ : ℝ), 0 < ρ ∧
      holderHeightSection C (V 0) = 0 ∧
      HasFDerivAt V (linkDegreeOneHolderInclusion C hsphere k hα₁.le) 0 ∧
      (∀ a ∈ ball 0 ρ, holderHeightDegreeOneL C hα₁.le k (V a) = a ∧
        isC2MinimalLinkGraph A (holderHeightSection C (V a))) ∧
      (∀ j : ℕ, ∃ W : E → linkNormalChartHolderSpace C (2 + j) α,
        AnalyticOnNhd ℝ W (ball 0 ρ) ∧ ∀ a ∈ ball 0 ρ,
          linkHigherHolderHeightInclusionL C hα₁.le j (W a) = V a) ∧
      (∀ i : Fin A.count,
        let v := fun a => holderHeightSection C (V a)
        let S := ball (0 : E) ρ ×ˢ (A.param i).source
        ContDiffOn ℝ ∞ (fun z : E × Vec l => (linkNormalGraphChart A (v z.1) i z.2).val) S ∧
        ContDiffOn ℝ ∞ (fun z : E × Vec l => linkPolarNormalTransportAt (v z.1) (A.param i z.2)) S) ∧
      ∀ (chart : NormalizedLinkChart A k) (L : ℝ), 0 < L →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (n : ℕ) (σ τS ε : ℝ) (bound : ℕ → ℝ → ℝ)
          (M : VarifoldMeasure (d + n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
          0 ≤ σ → 0 < τS → 2 * τS ≤ 1 → 0 ≤ ε → ε ≤ ε₀ →
          SimonData chart M Φ b σ τS L ε bound →
          SimonLinkFamilyAgreement chart (ball 0 ρ) (fun a => holderHeightSection C (V a)) b τS := by
  obtain ⟨V, ρ, hρ, hzero, hderiv, hfamily, hHigher, hJoint, hChart⟩ :=
    exists_analytic_minimalLinkFamily_identifying_normalizedCharts C hsphere hk hmin hα hα₁ hint
  refine ⟨V, ρ, hρ, hzero, hderiv, hfamily, hHigher, hJoint, ?_⟩
  intro chart L hL
  obtain ⟨O, hO, h0, _, hU, hmatch⟩ := hChart chart
  exact chart.exists_simonLinkFamilyAgreement_of_local_eq (hO.mem_nhds h0) hU hmatch L hL

end

end Schauder.Analyticity
