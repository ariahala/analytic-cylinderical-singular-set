import Schauder.Geometry.Sphere.LowModes.HmLowHighValueJetDecomposition
import Schauder.Geometry.Sphere.Spectral.HmProjectedPolynomialValueJetDensity

namespace Schauder

open scoped InnerProductSpace

noncomputable section

theorem LinkAtlas.exists_hmHighValueProjection_closedSpan_image
    (P : LinkAtlas 2 hmSphere) :
    ∃ T : LinkJetL2 P 0 →L[ℝ] LinkJetL2 P 0,
      (∀ x ∈ Submodule.span ℝ (hmLowJets P), T x = 0) ∧
      (∀ x ∈ hmHighSobolevSubspace P 0, T x = x) ∧
      ∀ S : Set (LinkJetL2 P 0),
        (Submodule.span ℝ S).topologicalClosure = hmTangentSobolevSubspace P 0 →
        (Submodule.span ℝ (T '' S)).topologicalClosure = hmHighSobolevSubspace P 0 := by
  let E := LinkJetL2 P 0
  let L := Submodule.span ℝ (hmLowJets P)
  let M := hmTangentSobolevSubspace P 0
  let H := hmHighSobolevSubspace P 0
  letI : CompleteSpace L := (isClosed_span_hmLowJets P).completeSpace_coe
  let proj := L.orthogonalProjectionOnto
  let T : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - L.subtypeL.comp proj
  have hT (x : E) : T x = x - (proj x : E) := rfl
  have hlower (x : E) :
      hmLowerJet P (r := 0) (s := 0) (le_refl 0) x = x := by
    apply (WithLp.equiv 2 _).injective
    funext t
    rcases t with ⟨j, i, a⟩
    rfl
  have hhigh (x : E) : x ∈ H ↔ x ∈ M ∧ x ∈ Lᗮ := by
    change (x ∈ M ∧ hmLowerJet P (Nat.zero_le 0) x ∈ Lᗮ) ↔ _
    rw [hlower]
  have horth (x : E) : T x ∈ Lᗮ := by
    rw [hT]
    exact L.sub_starProjection_mem_orthogonal x
  have hzero {x : E} (hx : x ∈ L) (ho : x ∈ Lᗮ) : x = 0 := by
    have hi : ⟪x, x⟫_ℝ = 0 := ho x hx
    rw [real_inner_self_eq_norm_sq, pow_two] at hi
    exact norm_eq_zero.mp ((mul_eq_zero.mp hi).elim id id)
  have hkill (x : E) (hx : x ∈ L) : T x = 0 := by
    have hlow : T x ∈ L := by
      rw [hT]
      exact L.sub_mem hx (proj x).property
    exact hzero hlow (horth x)
  have hfix (x : E) (hx : x ∈ Lᗮ) : T x = x := by
    have hp : (proj x : E) ∈ Lᗮ := by
      have h := (Lᗮ).sub_mem hx (horth x)
      rw [hT, sub_sub_cancel] at h
      exact h
    rw [hT, hzero (proj x).property hp, sub_zero]
  have hmaps (x : E) (hx : x ∈ M) : T x ∈ H := by
    obtain ⟨w, hw, _⟩ := P.existsUnique_hmLowHigh_valueJet_decomposition x hx
    have hwH : x - (w : E) ∈ H := hw
    have hd : (w : E) - (proj x : E) ∈ Lᗮ := by
      have he : (w : E) - (proj x : E) = T x - (x - (w : E)) := by
        rw [hT]
        abel
      rw [he]
      exact (Lᗮ).sub_mem (horth x) ((hhigh _).mp hwH).2
    have he : (w : E) = (proj x : E) :=
      sub_eq_zero.mp (hzero (L.sub_mem w.property (proj x).property) hd)
    rw [hT, ← he]
    exact hwH
  have hclosed : IsClosed (H : Set E) := by
    have hM : IsClosed (M : Set E) := by
      change IsClosed (closure _)
      exact isClosed_closure
    have he : (H : Set E) = (M : Set E) ∩ {x | T x = x} := by
      ext x
      change x ∈ H ↔ x ∈ M ∧ T x = x
      rw [hhigh]
      exact ⟨fun hx => ⟨hx.1, hfix x hx.2⟩, fun hx =>
        ⟨hx.1, hx.2 ▸ horth x⟩⟩
    rw [he]
    exact hM.inter (isClosed_eq T.continuous continuous_id)
  refine ⟨T, hkill, fun x hx => hfix x ((hhigh x).mp hx).2, ?_⟩
  intro S hS
  let A := Submodule.span ℝ S
  let B := Submodule.span ℝ (T '' S)
  change A.topologicalClosure = M at hS
  change B.topologicalClosure = H
  apply le_antisymm
  · change closure (B : Set E) ⊆ (H : Set E)
    apply closure_minimal _ hclosed
    change B ≤ H
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    apply hmaps x
    rw [← hS]
    change x ∈ closure (A : Set E)
    exact subset_closure (Submodule.subset_span hx)
  · intro x hx
    change x ∈ closure (B : Set E)
    have hpre : closure (A : Set E) ⊆ Set.preimage T (closure (B : Set E)) := by
      apply closure_minimal _ (isClosed_closure.preimage T.continuous)
      change A ≤ B.topologicalClosure.comap T.toLinearMap
      apply Submodule.span_le.mpr
      intro y hy
      change T y ∈ closure (B : Set E)
      exact subset_closure (Submodule.subset_span ⟨y, hy, rfl⟩)
    have hxA : x ∈ closure (A : Set E) := by
      change x ∈ A.topologicalClosure
      rw [hS]
      exact ((hhigh x).mp hx).1
    have hxT : T x ∈ closure (B : Set E) := hpre hxA
    rwa [hfix x ((hhigh x).mp hx).2] at hxT

end

end Schauder
