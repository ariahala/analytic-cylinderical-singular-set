import Schauder.Geometry.Sphere.LowModes.HmLowJetSpanClosed
import Schauder.Geometry.Sphere.LowModes.HmLowJetsInTangentSobolev
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

namespace Schauder

open scoped InnerProductSpace

/-- Every completed tangent value jet has a unique low component whose subtraction leaves a high value jet. -/
theorem LinkAtlas.existsUnique_hmLowHigh_valueJet_decomposition
    (P : LinkAtlas 2 hmSphere) (v : LinkJetL2 P 0)
    (hv : v ∈ hmTangentSobolevSubspace P 0) :
    ∃! w : ↥(Submodule.span ℝ (hmLowJets P)),
      v - (w : LinkJetL2 P 0) ∈ hmHighSobolevSubspace P 0 := by
  let L := Submodule.span ℝ (hmLowJets P)
  letI : CompleteSpace L := (isClosed_span_hmLowJets P).completeSpace_coe
  have hspan : L ≤ hmTangentSobolevSubspace P 0 :=
    Submodule.span_le.mpr (hmLowJets_subset_hmTangentSobolevSubspace P)
  have hlower (u : LinkJetL2 P 0) :
      hmLowerJet P (r := 0) (s := 0) (le_refl 0) u = u := by
    apply (WithLp.equiv 2 _).injective
    funext t
    rcases t with ⟨j, i, a⟩
    rfl
  let w : L := L.orthogonalProjectionOnto v
  have horth : v - (w : LinkJetL2 P 0) ∈ Lᗮ := by
    first
    | exact L.sub_starProjection_mem_orthogonal v
    | exact L.sub_orthogonalProjectionOnto_mem_orthogonal v
    | exact L.sub_orthogonalProjection_mem_orthogonal v
  refine ⟨w, ?_, ?_⟩
  · change (v - (w : LinkJetL2 P 0) ∈ hmTangentSobolevSubspace P 0) ∧
      (hmLowerJet P (Nat.zero_le 0) (v - (w : LinkJetL2 P 0)) ∈ Lᗮ)
    rw [hlower]
    exact ⟨(hmTangentSobolevSubspace P 0).sub_mem hv (hspan w.property), horth⟩
  · intro w' hw'
    change (v - (w' : LinkJetL2 P 0) ∈ hmTangentSobolevSubspace P 0) ∧
      (hmLowerJet P (Nat.zero_le 0) (v - (w' : LinkJetL2 P 0)) ∈ Lᗮ) at hw'
    rw [hlower] at hw'
    let d : LinkJetL2 P 0 := (w' : LinkJetL2 P 0) - (w : LinkJetL2 P 0)
    have hdLow : d ∈ L := L.sub_mem w'.property w.property
    have hdOrth : d ∈ Lᗮ := by
      have hd : d = (v - (w : LinkJetL2 P 0)) - (v - (w' : LinkJetL2 P 0)) := by
        dsimp only [d]
        abel
      rw [hd]
      exact (Lᗮ).sub_mem horth hw'.2
    have hinner : ⟪d, d⟫_ℝ = 0 := hdOrth d hdLow
    have hsq : ‖d‖ * ‖d‖ = 0 := by
      rw [real_inner_self_eq_norm_sq, pow_two] at hinner
      exact hinner
    have hdZero : d = 0 :=
      norm_eq_zero.mp ((mul_eq_zero.mp hsq).elim id id)
    exact Subtype.ext (sub_eq_zero.mp hdZero)

end Schauder
