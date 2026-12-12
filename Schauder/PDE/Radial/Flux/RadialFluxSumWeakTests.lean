import Schauder.PDE.Radial.Flux.RadialFluxCoordinateDivergence
import Schauder.PDE.Radial.Flux.RadialFluxHyperplaneRemoval

namespace Schauder

open MeasureTheory
open scoped BigOperators

/-- Assemble the signed coordinate identities for a fixed test, ignoring a null set
in the pointwise source identity. -/
theorem weak_divergence_of_coordinate_test_identities
    {ι X F : Type*} [Fintype ι] [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure X) (s bad : Set X) (φ : X → ℝ) (q : X → F) (D B : ι → X → F)
    (hbad : (μ.restrict s) bad = 0)
    (hpoint : ∀ x, x ∉ bad → (∑ i, D i x) = q x)
    (hD : ∀ i, Integrable (fun x => φ x • D i x) (μ.restrict s))
    (hB : ∀ i, Integrable (B i) (μ.restrict s))
    (hibp : ∀ i, (∫ x, φ x • D i x ∂(μ.restrict s)) =
      -(∫ x, B i x ∂(μ.restrict s))) :
    Integrable (fun x => φ x • q x) (μ.restrict s) ∧
      (∫ x, φ x • q x ∂(μ.restrict s)) =
        -(∫ x, (∑ i, B i x) ∂(μ.restrict s)) := by
  have hgood : ∀ᵐ x ∂(μ.restrict s), x ∉ bad := by
    have hset : {x : X | ¬ (x ∉ bad)} = bad := by
      ext x
      change (¬ ¬ (x ∈ bad)) ↔ x ∈ bad
      exact not_not
    rw [ae_iff, hset]
    exact hbad
  let T (i : ι) (x : X) : F := φ x • D i x
  have hsource :
      (fun x => φ x • q x) =ᵐ[μ.restrict s] (fun x => ∑ i, T i x) :=
    hgood.mono fun x hx => by
      change φ x • q x = ∑ i, φ x • D i x
      rw [← hpoint x hx, Finset.smul_sum]
  have hsum : Integrable (fun x => ∑ i, T i x) (μ.restrict s) := by
    first
    | exact integrable_finsetSum Finset.univ (fun i _ => hD i)
    | simpa only [Finset.sum_apply] using
        (integrable_finsetSum Finset.univ (f := T) (fun i _ => hD i))
  have hintegral (A : ι → X → F)
      (hA : ∀ i, Integrable (A i) (μ.restrict s)) :
      (∫ x, (∑ i, A i x) ∂(μ.restrict s)) =
        ∑ i, ∫ x, A i x ∂(μ.restrict s) := by
    exact integral_finsetSum Finset.univ (fun i _ => hA i)
  refine ⟨hsum.congr hsource.symm, ?_⟩
  calc
    (∫ x, φ x • q x ∂(μ.restrict s)) =
        ∫ x, (∑ i, T i x) ∂(μ.restrict s) := integral_congr_ae hsource
    _ = ∑ i, ∫ x, T i x ∂(μ.restrict s) := hintegral T hD
    _ = ∑ i, -(∫ x, B i x ∂(μ.restrict s)) :=
      Finset.sum_congr rfl (fun i _ => hibp i)
    _ = -(∫ x, (∑ i, B i x) ∂(μ.restrict s)) := by
      rw [Finset.sum_neg_distrib, hintegral B hB]

end Schauder
