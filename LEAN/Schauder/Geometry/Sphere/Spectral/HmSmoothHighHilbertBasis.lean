import Schauder.Geometry.Sphere.Spectral.HmHighHilbertBasis
import Schauder.Geometry.Sphere.Sobolev.HmWeightedJetLinearity

/-! Smooth tangent eigenfields spanning the completed high value space. -/

namespace Schauder

open private Schauder.exists_hmHighEigenjetSubmodules_of_domain
  Schauder.topologicalClosure_span_hmHigh_of_image
  Schauder.exists_hmHighHilbertBasis_of_submodules
  from Schauder.Geometry.Sphere.Spectral.HmHighHilbertBasis

/-- The high value space has a Hilbert basis whose eigenjets retain the
order-two covariant derivatives of a chartwise smooth tangent field. -/
theorem LinkAtlas.exists_hmSmoothHighHilbertBasis (P : LinkAtlas 2 hmSphere) :
    ∃ (I : Set ℕ) (b : HilbertBasis I ℝ (HmSobolev P 0)) (μ : I → ℝ),
      ∀ i, 4 ≤ μ i ∧ b i ∈ hmSmoothEigenjets P (μ i) := by
  let D := Submodule.span ℝ (hmSmoothTangentJets P 2)
  obtain ⟨S, hD⟩ := Schauder.exists_hmHighEigenjetSubmodules_of_domain P D
  have hS (μ : ℝ) : (S μ : Set (HmSobolev P 0)) = hmSmoothEigenjets P μ := by
    rw [hD]
    ext v
    constructor
    · rintro ⟨u, hlower, hgraph, hu⟩
      change u.val ∈ (↑D : Set (LinkJetL2 P 2)) at hu
      rw [show (↑D : Set (LinkJetL2 P 2)) = hmSmoothTangentJets P 2 from
        span_hmSmoothTangentJets_eq P 2] at hu
      obtain ⟨U, htan, hsmooth, hrep⟩ := hu
      exact ⟨u, U, hlower, hgraph, htan, hsmooth, hrep⟩
    · rintro ⟨u, U, hlower, hgraph, htan, hsmooth, hrep⟩
      exact ⟨u, hlower, hgraph, Submodule.subset_span ⟨U, htan, hsmooth, hrep⟩⟩
  have heigen (μ : ℝ) (v : HmSobolev P 0) (hv : v ∈ S μ) : v ∈ hmHighEigenjets P μ := by
    change v ∈ (S μ : Set (HmSobolev P 0)) at hv
    rw [hS] at hv
    obtain ⟨u, _, hlower, hgraph, _, _, _⟩ := hv
    exact ⟨u, hlower, hgraph⟩
  let B : Set (HmSobolev P 0) := {v | ∃ μ : ℝ, 4 ≤ μ ∧ v ∈ S μ}
  have hspan : (Submodule.span ℝ B).topologicalClosure = ⊤ := by
    apply Schauder.topologicalClosure_span_hmHigh_of_image P B
    have hImage : (Subtype.val : HmSobolev P 0 → LinkJetL2 P 0) '' B =
        {v | ∃ (μ : ℝ) (w : HmSobolev P 0), 4 ≤ μ ∧ v = w.val ∧
          w ∈ hmSmoothEigenjets P μ} := by
      ext v
      constructor
      · rintro ⟨w, ⟨μ, hμ, hw⟩, rfl⟩
        change w ∈ (S μ : Set (HmSobolev P 0)) at hw
        rw [hS] at hw
        exact ⟨μ, w, hμ, rfl, hw⟩
      · rintro ⟨μ, w, hμ, rfl, hw⟩
        refine ⟨w, ⟨μ, hμ, ?_⟩, rfl⟩
        change w ∈ (S μ : Set (HmSobolev P 0))
        rwa [hS]
    rw [hImage, P.closedSpan_hmSmoothGapFourEigenjetValues]
  obtain ⟨I, b, μ, hμ⟩ := Schauder.exists_hmHighHilbertBasis_of_submodules P S heigen hspan
  refine ⟨I, b, μ, fun i => ⟨(hμ i).1, ?_⟩⟩
  have h := (hμ i).2
  change b i ∈ (S (μ i) : Set (HmSobolev P 0)) at h
  rwa [hS] at h

end Schauder
