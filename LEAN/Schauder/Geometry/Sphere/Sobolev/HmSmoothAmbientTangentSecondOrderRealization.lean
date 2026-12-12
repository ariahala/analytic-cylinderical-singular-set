import Schauder.Geometry.Sphere.Sobolev.HmContinuousValueJetMemLp
import Schauder.Geometry.Sphere.Sobolev.HmAmbientTangentFirstJetMemLp
import Schauder.Geometry.Sphere.Sobolev.HmAmbientTangentSecondJetMemLp
import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

namespace Schauder

open MeasureTheory
open scoped InnerProductSpace

theorem LinkAtlas.exists_hmTangentSobolev_two_of_smooth_ambient
    (P : LinkAtlas 2 hmSphere) (U : Vec 3 → Vec 3)
    (hU : ContDiff ℝ ⊤ U)
    (htan : ∀ θ : hmSphere, ⟪U θ.val, θ.val⟫_ℝ = 0) :
    ∃ v : LinkJetL2 P 2, v ∈ hmTangentSobolevSubspace P 2 ∧
      ∀ t : LinkJetIndex P 2, ∀ᵐ p ∂(volume : Measure (Vec 2)),
        (v t) p = hmWeightedJet P (fun θ : hmSphere => U θ.val) t p := by
  let u (θ : hmSphere) : Vec 3 := U θ.val
  have hu : Continuous u := hU.continuous.comp continuous_subtype_val
  have hsmooth (i : Fin P.count) (n : ℕ) :
      ContDiffOn ℝ n (fun p => u ((P.param i) p)) (P.param i).source := by
    have hUn : ContDiff ℝ n U := hU.of_le le_top
    exact hUn.comp_contDiffOn (P.smooth_param i n)
  have hLp (t : LinkJetIndex P 2) :
      MemLp (hmWeightedJet P u t) 2 (volume : Measure (Vec 2)) := by
    obtain ⟨k, i, a⟩ := t
    obtain ⟨j, hj⟩ := k
    have hjcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hjcases with h | h | h
    · subst j
      exact P.memLp_hmWeightedJet_zero_of_continuous u hu ⟨0, (i, a)⟩
    · subst j
      exact P.memLp_hmWeightedJet_one_of_ambient U (hU.of_le le_top) htan i a
    · subst j
      exact P.memLp_hmWeightedJet_two_of_ambient U (hU.of_le le_top) htan i a
  let v : LinkJetL2 P 2 :=
    WithLp.toLp 2 (fun t : LinkJetIndex P 2 => (hLp t).toLp (hmWeightedJet P u t))
  have hv (t : LinkJetIndex P 2) : ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (v t) p = hmWeightedJet P u t p := by
    change ∀ᵐ p ∂(volume : Measure (Vec 2)),
      ((hLp t).toLp (hmWeightedJet P u t)) p = hmWeightedJet P u t p
    exact (hLp t).coeFn_toLp
  refine ⟨v, ?_, hv⟩
  unfold hmTangentSobolevSubspace
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  exact ⟨u, htan, hsmooth, hv⟩

end Schauder
