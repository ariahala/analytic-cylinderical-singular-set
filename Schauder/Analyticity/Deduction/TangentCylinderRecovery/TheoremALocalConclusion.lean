import Schauder.Analyticity.TheoremA

/-! # Restricting Simon's witness to the neighborhood in Theorem A

The two local geometric inputs used at the end of the manuscript are singularity
on the graph and regularity of the support off it. All density, tangent, and
origin normalizations below come from the original Simon witness. -/

namespace Schauder.Analyticity

open Set Metric

variable {d l k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {chart : NormalizedLinkChart A k} {M : VarifoldMeasure (d + n)}
  {Φ : Vec n → Vec d} {b : Vec n → chart.domain} {σ τS C ε τ : ℝ}
  {bound : ℕ → ℝ → ℝ}

/-- Restrict Simon's density graph to the box of radius `τ / 2` while keeping
the graph parametrized on the full ball of radius `τ`. -/
theorem SimonData.density_eq_graph_on_smaller_box
    (h : SimonData chart M Φ b σ τS C ε bound) (hτ : 0 < τ) (hτS : τ ≤ τS) :
    (splitCoords d n '' densityStratum (k + n) M
        (surfaceVarifold (k + n) (modelCylinder Γ n))) ∩ box d n (τ / 2) =
      stratumGraph Φ τ ∩ box d n (τ / 2) := by
  have half_le : τ / 2 ≤ τ := by linarith
  have le_large : τ ≤ 2 * τS := by linarith
  ext p
  constructor
  · rintro ⟨hp, hbox⟩
    have hlarge : p ∈ box d n (2 * τS) :=
      ⟨ball_subset_ball (half_le.trans le_large) hbox.1,
        ball_subset_ball (half_le.trans le_large) hbox.2⟩
    have hgraph : p ∈ stratumGraph Φ (2 * τS) := by
      rw [← h.density_graph]
      exact ⟨hp, hlarge⟩
    obtain ⟨y, _, rfl⟩ := hgraph
    exact ⟨⟨y, ball_subset_ball half_le hbox.2, rfl⟩, hbox⟩
  · rintro ⟨⟨y, hy, rfl⟩, hbox⟩
    have hgraph : (Φ y, y) ∈ stratumGraph Φ (2 * τS) :=
      ⟨y, ball_subset_ball le_large hy, rfl⟩
    rw [← h.density_graph] at hgraph
    exact ⟨hgraph.1, hbox⟩

/-- Combine analyticity of the two traces and the local geometric coverage
with the normalizations and tangent identities of the same Simon witness. -/
theorem SimonData.analyticCylindricalStratum_of_local_geometry
    (h : SimonData chart M Φ b σ τS C ε bound) (hτ : 0 < τ) (hτS : τ ≤ τS)
    (hΦ : AnalyticOnNhd ℝ Φ (ball 0 τ))
    (hb : AnalyticOnNhd ℝ (fun y => (b y).val) (ball 0 τ))
    (hsingular : ∀ y, (Φ y, y) ∈ box d n (τ / 2) →
      (splitCoords d n).symm (Φ y, y) ∉ regularSet (k + n) (weight M).support)
    (hregular : ∀ p ∈ (weight M).support, splitCoords d n p ∈ box d n (τ / 2) →
      (splitCoords d n p).1 ≠ Φ (splitCoords d n p).2 →
      p ∈ regularSet (k + n) (weight M).support) :
    AnalyticCylindricalStratum chart M Φ b τ := by
  have hdensity := h.density_eq_graph_on_smaller_box hτ hτS
  refine ⟨hτ, hΦ, h.graph_zero, h.tilt_zero, ?_, hdensity,
    fun y hy => h.tangent_unique y (ball_subset_ball (by linarith : τ ≤ 2 * τS) hy),
    h.link_zero, fun y hy => (hΦ y hy).fderiv.prod (hb y hy)⟩
  ext q
  constructor
  · rintro ⟨⟨p, ⟨hp, hn⟩, rfl⟩, hbox⟩
    have heq : (splitCoords d n p).1 = Φ (splitCoords d n p).2 :=
      Classical.byContradiction fun hne => hn (hregular p hp hbox hne)
    rw [hdensity]
    exact ⟨⟨_, ball_subset_ball (by linarith : τ / 2 ≤ τ) hbox.2,
      Prod.ext heq.symm rfl⟩, hbox⟩
  · rintro hq
    obtain ⟨⟨y, _, rfl⟩, hbox⟩ := hdensity ▸ hq
    obtain ⟨p, hp, he⟩ := hq.1
    have hp' : p = (splitCoords d n).symm (Φ y, y) :=
      (splitCoords d n).eq_symm_apply.mpr he
    exact ⟨⟨p, ⟨hp.1, hp' ▸ hsingular y hbox⟩, he⟩, hbox⟩

/-- When the degree-one space is zero, the original cylinder parameter is
constant, as in the final case of the manuscript's moment argument. -/
theorem NormalizedLinkChart.analyticOnNhd_parameter_of_degreeOne_eq_bot
    (chart : NormalizedLinkChart A k) (hzero : linkDegreeOneSubspace A k = ⊥)
    (b : Vec n → chart.domain) (s : Set (Vec n)) :
    AnalyticOnNhd ℝ (fun y => (b y).val) s := by
  have hb : (fun y => (b y).val) = fun _ => 0 := by
    funext y
    apply Subtype.ext
    have hy := (b y).val.property
    simpa [hzero] using hy
  rw [hb]
  exact analyticOnNhd_const

end Schauder.Analyticity
