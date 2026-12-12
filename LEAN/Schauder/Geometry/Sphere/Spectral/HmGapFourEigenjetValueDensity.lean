import Schauder.Geometry.Sphere.Spectral.HmHarmonicCoordinateProductEigenjetSpan
import Schauder.Geometry.Sphere.Spectral.HmHighValueProjectedGeneratorsDensity
import Schauder.Geometry.Sphere.Spectral.HmHighDegreeDiagonalBound

open private MvPolynomial.laplacian from Schauder.Geometry.Sphere.Polynomials.HmHarmonicRadialPowerLaplacian

namespace Schauder

open MeasureTheory

noncomputable section

/-- The high order-zero space is generated densely by values of graph eigenjets with angular eigenvalue at least four. -/
theorem LinkAtlas.closedSpan_hmSmoothGapFourEigenjetValues (P : LinkAtlas 2 hmSphere) :
    (Submodule.span ℝ {w : LinkJetL2 P 0 |
      ∃ (eigenvalue : ℝ) (v : HmSobolev P 0),
        4 ≤ eigenvalue ∧ w = v.val ∧ v ∈ hmSmoothEigenjets P eigenvalue}).topologicalClosure =
      hmHighSobolevSubspace P 0 := by
  let A : Set (LinkJetL2 P 0) := {w | ∃ (d : ℕ)
      (p : MvPolynomial (Fin 3) ℝ) (a : Fin 3),
    p.IsHomogeneous d ∧ MvPolynomial.laplacian p = 0 ∧
      ∀ t : LinkJetIndex P 0, ∀ᵐ x ∂(volume : Measure (Vec 2)),
        (w t) x = hmWeightedJet P (fun θ : hmSphere =>
          MvPolynomial.eval (fun i => θ.val i) p •
            hmTangentProjection θ (EuclideanSpace.single a 1)) t x}
  let D : Set (LinkJetL2 P 0) := {w | ∃ (d : ℕ) (v : HmSobolev P 0),
    2 ≤ d ∧ w = v.val ∧ v ∈ hmSmoothEigenjets P (((d : ℝ) * ((d : ℝ) + 1)) - 2)}
  let B : Set (LinkJetL2 P 0) := {w | ∃ (eigenvalue : ℝ) (v : HmSobolev P 0),
    4 ≤ eigenvalue ∧ w = v.val ∧ v ∈ hmSmoothEigenjets P eigenvalue}
  change (Submodule.span ℝ B).topologicalClosure = hmHighSobolevSubspace P 0

  obtain ⟨T, hkill, hfix, hImage⟩ := P.exists_hmHighValueProjection_closedSpan_image
  have hA : (Submodule.span ℝ A).topologicalClosure = hmTangentSobolevSubspace P 0 :=
    P.closedSpan_hmHarmonicCoordinateProduct_valueJets
  have hproj : (Submodule.span ℝ (T '' A)).topologicalClosure =
      hmHighSobolevSubspace P 0 :=
    hImage A hA
  have hgap (d : ℕ) (hd : 2 ≤ d) : 4 ≤ (d : ℝ) * ((d : ℝ) + 1) - 2 := by
    have h := hm_high_degree_diagonal_bound ({()} : Finset Unit)
      (fun _ => d) (fun _ => 1) (fun _ _ => hd)
    simpa only [Finset.sum_singleton, one_pow, mul_one] using h

  have hmap : Submodule.span ℝ (hmLowJets P ∪ D) ≤
      (Submodule.span ℝ B).comap T.toLinearMap := by
    apply Submodule.span_le.mpr
    intro w hw
    change T w ∈ Submodule.span ℝ B
    change w ∈ hmLowJets P ∨ w ∈ D at hw
    rcases hw with hlow | hhigh
    · rw [hkill w (Submodule.subset_span hlow)]
      exact (Submodule.span ℝ B).zero_mem
    · obtain ⟨d, v, hd, rfl, hv⟩ := hhigh
      rw [hfix v.val v.property]
      exact Submodule.subset_span ⟨_, v, hgap d hd, rfl, hv⟩

  have himageSpan : Submodule.span ℝ (T '' A) ≤ Submodule.span ℝ B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨d, p, a, hp, hlap, hrep⟩ := hw
    have hwSpan : w ∈ Submodule.span ℝ (hmLowJets P ∪ D) :=
      P.hmHarmonicCoordinateProduct_valueJet_mem_span_low_smooth_high d p hp hlap a w hrep
    exact hmap hwSpan

  have hclosed : IsClosed (hmHighSobolevSubspace P 0 : Set (LinkJetL2 P 0)) := by
    rw [← hproj]
    exact isClosed_closure
  apply le_antisymm
  · change closure (Submodule.span ℝ B : Set (LinkJetL2 P 0)) ⊆
      (hmHighSobolevSubspace P 0 : Set (LinkJetL2 P 0))
    apply closure_minimal _ hclosed
    change Submodule.span ℝ B ≤ hmHighSobolevSubspace P 0
    apply Submodule.span_le.mpr
    rintro _ ⟨_, v, _, rfl, _⟩
    exact v.property
  · rw [← hproj]
    exact Submodule.topologicalClosure_mono himageSpan

/-- The high order-zero space is generated densely by values of graph eigenjets with angular eigenvalue at least four. -/
theorem LinkAtlas.closedSpan_hmGapFourEigenjetValues (P : LinkAtlas 2 hmSphere) :
    (Submodule.span ℝ {w : LinkJetL2 P 0 |
      ∃ (eigenvalue : ℝ) (u : HmSobolev P 2) (v : HmSobolev P 0),
        4 ≤ eigenvalue ∧ w = v.val ∧
        hmLowerJet P (show 0 ≤ 2 by decide) u.val = v.val ∧
        has_hm_angular_image P (s := 0) u (eigenvalue • v)}).topologicalClosure =
      hmHighSobolevSubspace P 0 := by
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal _ _ (isClosed_hmHighSobolevSubspace P 0)
    apply Submodule.span_le.mpr
    rintro _ ⟨_, _, v, _, rfl, _, _⟩
    exact v.property
  · refine P.closedSpan_hmSmoothGapFourEigenjetValues.symm.le.trans ?_
    apply Submodule.topologicalClosure_mono (Submodule.span_mono _)
    rintro _ ⟨μ, v, hμ, rfl, u, U, hlower, hgraph, _, _, _⟩
    exact ⟨μ, u, v, hμ, rfl, hlower, hgraph⟩

end

end Schauder
