import Schauder.Geometry.Sphere.Sobolev.HmContinuousValueJetMemLp

namespace Schauder

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

/-- A continuous, chart-smooth tangent field has a represented jet in the sphere's order-zero Sobolev space before low-mode projection. -/
theorem LinkAtlas.exists_hmTangentSobolev_valueJet (P : LinkAtlas 2 hmSphere)
    (u : hmSphere → Vec 3) (hu : Continuous u)
    (htan : ∀ θ : hmSphere, ⟪u θ, θ.val⟫_ℝ = 0)
    (hsmooth : ∀ (i : Fin P.count) (a : ℕ),
      ContDiffOn ℝ a (fun p => u ((P.param i) p)) (P.param i).source) :
    ∃ v : LinkJetL2 P 0, v ∈ hmTangentSobolevSubspace P 0 ∧
      ∀ t : LinkJetIndex P 0, ∀ᵐ p ∂(volume : Measure (Vec 2)),
        (v t) p = hmWeightedJet P u t p := by
  have hmem (t : LinkJetIndex P 0) :
      MemLp (hmWeightedJet P u t) 2 (volume : Measure (Vec 2)) :=
    P.memLp_hmWeightedJet_zero_of_continuous u hu t
  let v : LinkJetL2 P 0 :=
    WithLp.toLp 2 (fun t : LinkJetIndex P 0 =>
      (hmem t).toLp (hmWeightedJet P u t))
  have hv (t : LinkJetIndex P 0) : ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (v t) p = hmWeightedJet P u t p := by
    change ∀ᵐ p ∂(volume : Measure (Vec 2)),
      ((hmem t).toLp (hmWeightedJet P u t)) p = hmWeightedJet P u t p
    exact (hmem t).coeFn_toLp
  refine ⟨v, ?_, hv⟩
  unfold hmTangentSobolevSubspace
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  exact ⟨u, htan, hsmooth, hv⟩

end

end Schauder
