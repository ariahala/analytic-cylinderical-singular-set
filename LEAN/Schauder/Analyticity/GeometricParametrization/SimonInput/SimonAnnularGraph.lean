import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonWitnessOverlapGeometryCoverage
import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonData

/-! # A single aligned graph in the annular comparison of Proposition 2.6 -/

namespace Schauder.Analyticity

open Set Metric

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The graph, its domain, and the estimates on that graph at one Simon center and scale. -/
structure SimonAnnularGraph (chart : NormalizedLinkChart A k) (M : VarifoldMeasure (d+n))
    (Φ : Vec n → Vec d) (b : Vec n → chart.domain) (bounds : ℕ → ℝ → ℝ) (ε σ : ℝ)
    (c : Point n) where
  domain : Set (UnitAnnulusPhysicalBase Γ n)
  height : UnitAnnulusPhysicalBase Γ n → Vec d
  annulus :
    let θ := linkDirection (chart.height (b c.2)).val
    let align := fun x => inverseSpineRotation (fderiv ℝ Φ c.2) (x-(Φ c.2,c.2))
    RescaledSimonAnnulus A θ (align '' (splitCoords d n '' (weight M).support))
      (align '' (splitCoords d n '' regularSet (k+n) (weight M).support)) c.1
      (bounds 2 (1/2) * ε * c.1 ^ σ) domain height
  jets : RescaledSimonHeightBounds A height bounds ε c.1 σ

variable {chart : NormalizedLinkChart A k} {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d}
  {b : Vec n → chart.domain} {bounds : ℕ → ℝ → ℝ} {ε σ τ K : ℝ} {c : Point n}

theorem SimonData.nonempty_annularGraph (hs : SimonData chart M Φ b σ τ K ε bounds)
    (hy : c.2 ∈ ball 0 τ) (hr : 0 < c.1) (hrτ : c.1 < τ/16) :
    Nonempty (SimonAnnularGraph chart M Φ b bounds ε σ c) := by
  obtain ⟨W,w,hw,hj⟩ := hs.annular.exists_rescaledSimonAnnulus_with_jets hy hr hrτ
  exact ⟨⟨W,w,hw,hj⟩⟩

/-- Writing this aligned graph in the original horizontal coordinates. -/
noncomputable def SimonAnnularGraph.horizontal (w : SimonAnnularGraph chart M Φ b bounds ε σ c) :
    UnitAnnulusPhysicalBase Γ n → Vec d :=
  witnessHorizontalHeight (witnessRotatedGraphError (spineRotationCLM (fderiv ℝ Φ c.2))
    (linkDirection (chart.height (b c.2)).val) w.height)

/-- The controlled radial and axial parameter window covers the support in the aligned solid. -/
def SimonAnnularGraph.CoversSolid (w : SimonAnnularGraph chart M Φ b bounds ε σ c) : Prop :=
  let θ := linkDirection (chart.height (b c.2)).val
  let align := fun x => inverseSpineRotation (fderiv ℝ Φ c.2) (x-(Φ c.2,c.2))
  (align '' (splitCoords d n '' (weight M).support)) ∩ annularSolid c.1 ⊆
    (fun p => c.1 • rescaledSimonGraph θ w.height p) '' witnessParameterRegion Γ n 3

/-- A small height at each preimage of the solid suffices for coverage by the controlled window. -/
theorem SimonAnnularGraph.coversSolid_of_height_bound (w : SimonAnnularGraph chart M Φ b bounds ε σ c)
    (hr : 0 < c.1) (hθ : ∀ ξ, ‖linkDirection (chart.height (b c.2)).val ξ‖ = 1)
    (h : ∀ p ∈ w.domain, c.1 • rescaledSimonGraph (linkDirection (chart.height (b c.2)).val) w.height p
      ∈ annularSolid c.1 → ‖w.height p‖ ≤ 1/8) : w.CoversSolid :=
  w.annulus.support_inter_subset_image_controlled_of_height_bound hr hθ h

end Schauder.Analyticity
