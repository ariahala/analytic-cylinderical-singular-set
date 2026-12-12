import Schauder.Geometry.Sphere.LowModes.HmTranslationWeightedTrace
import Schauder.Geometry.Sphere.LowModes.HmRotationWeightedKernel

namespace Schauder

open MeasureTheory
open scoped BigOperators

/-- The shifted angular trace vanishes on every represented second jet of a translation or rotation. -/
theorem ae_hm_shifted_trace_eq_zero_of_represented_low_mode
    (P : LinkAtlas 2 hmSphere) (u : hmSphere → Vec 3) (v : LinkJetL2 P 2)
    (hmode : (∃ c : Vec 3, u = fun θ => hmTangentProjection θ c) ∨
      (∃ c : Vec 3, u = hmRotationMode c))
    (hrep : ∀ t : LinkJetIndex P 2, ∀ᵐ x ∂(volume : Measure (Vec 2)),
      (v t) x = hmWeightedJet P u t x) :
    ∀ i : Fin P.count, ∀ᵐ x ∂(volume : Measure (Vec 2)),
      -(∑ a : Fin 3, (hmJetComponent P v 2 (by decide) i (fun _ => a)) x) -
        (hmJetComponent P v 0 (Nat.zero_le 2) i Fin.elim0) x = 0 := by
  intro i
  have hvalue : ∀ᵐ x ∂(volume : Measure (Vec 2)),
      (hmJetComponent P v 0 (Nat.zero_le 2) i Fin.elim0) x =
        hmWeightedJet P (s := 2) u ⟨⟨0, by decide⟩, (i, Fin.elim0)⟩ x :=
    hrep ⟨⟨0, by decide⟩, (i, Fin.elim0)⟩
  have hdiag : ∀ᵐ x ∂(volume : Measure (Vec 2)), ∀ a : Fin 3,
      (hmJetComponent P v 2 (by decide) i (fun _ => a)) x =
        hmWeightedJet P (s := 2) u ⟨⟨2, by decide⟩, (i, fun _ => a)⟩ x :=
    ae_all_iff.mpr fun a => hrep ⟨⟨2, by decide⟩, (i, fun _ => a)⟩
  filter_upwards [hvalue, hdiag] with x h₀ h₂
  rw [Finset.sum_congr rfl (fun a _ => h₂ a), h₀]
  by_cases hx : x ∈ P.integrationCell i
  · rcases hmode with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · rw [P.sum_hmWeightedJet_two_translation c i x, neg_neg, sub_self]
    · calc
        _ = -((∑ a : Fin 3, hmWeightedJet P (s := 2) (hmRotationMode c)
                ⟨⟨2, by decide⟩, (i, fun _ => a)⟩ x) +
              hmWeightedJet P (s := 2) (hmRotationMode c)
                ⟨⟨0, by decide⟩, (i, Fin.elim0)⟩ x) := by abel
        _ = 0 := by
          rw [P.hm_rotation_weighted_shifted_trace_eq_zero c i x hx, neg_zero]
  · simp [hmWeightedJet, hx]

end Schauder
