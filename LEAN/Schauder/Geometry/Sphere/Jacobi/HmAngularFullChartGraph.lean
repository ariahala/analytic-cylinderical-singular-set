import Schauder.Geometry.Sphere.Sobolev.HmTangentJetCellSupport

namespace Schauder

open MeasureTheory
open scoped BigOperators

noncomputable section

theorem has_hm_angular_image_iff_ae_full_chart
    (P : LinkAtlas 2 hmSphere) {s : ℕ}
    (u : HmSobolev P (s + 2)) (v : HmSobolev P s) :
    has_hm_angular_image P u v ↔
      ∀ i : Fin P.count, ∀ᵐ x ∂(volume : Measure (Vec 2)),
        let u₀ := (hmJetComponent P u.val 0 (Nat.zero_le _) i Fin.elim0) x
        let v₀ := (hmJetComponent P v.val 0 (Nat.zero_le _) i Fin.elim0) x
        let lap := ∑ a : Fin 3,
          (hmJetComponent P u.val 2 (by omega) i (fun _ => a)) x
        v₀ = -lap - u₀ := by
  unfold has_hm_angular_image
  constructor
  · intro h i
    have hu₀ : ∀ᵐ p ∂(volume : Measure (Vec 2)),
        p ∉ P.integrationCell i →
          (hmJetComponent P u.val 0 (Nat.zero_le _) i Fin.elim0) p = 0 := by
      change ∀ᵐ p ∂(volume : Measure (Vec 2)),
        p ∉ P.integrationCell i →
          (u.val ⟨⟨0, Nat.lt_succ_of_le (Nat.zero_le (s + 2))⟩,
            (i, Fin.elim0)⟩) p = 0
      exact ae_eq_zero_off_integrationCell_hmTangentSobolev P
        u.property.1
        ⟨⟨0, Nat.lt_succ_of_le (Nat.zero_le (s + 2))⟩, (i, Fin.elim0)⟩
    have hv₀ : ∀ᵐ p ∂(volume : Measure (Vec 2)),
        p ∉ P.integrationCell i →
          (hmJetComponent P v.val 0 (Nat.zero_le _) i Fin.elim0) p = 0 := by
      change ∀ᵐ p ∂(volume : Measure (Vec 2)),
        p ∉ P.integrationCell i →
          (v.val ⟨⟨0, Nat.lt_succ_of_le (Nat.zero_le s)⟩,
            (i, Fin.elim0)⟩) p = 0
      exact ae_eq_zero_off_integrationCell_hmTangentSobolev P
        v.property.1
        ⟨⟨0, Nat.lt_succ_of_le (Nat.zero_le s)⟩, (i, Fin.elim0)⟩
    have hdiag : ∀ᵐ p ∂(volume : Measure (Vec 2)), ∀ a : Fin 3,
        p ∉ P.integrationCell i →
          (hmJetComponent P u.val 2 (by omega) i (fun _ => a)) p = 0 := by
      apply ae_all_iff.mpr
      intro a
      change ∀ᵐ p ∂(volume : Measure (Vec 2)),
        p ∉ P.integrationCell i →
          (u.val ⟨⟨2, Nat.lt_succ_of_le (show 2 ≤ s + 2 by omega)⟩,
            (i, fun _ => a)⟩) p = 0
      exact ae_eq_zero_off_integrationCell_hmTangentSobolev P
        u.property.1
        ⟨⟨2, Nat.lt_succ_of_le (show 2 ≤ s + 2 by omega)⟩,
          (i, fun _ => a)⟩
    filter_upwards [h i, hu₀, hv₀, hdiag] with p hcell hu hv hd
    by_cases hp : p ∈ P.integrationCell i
    · exact hcell hp
    · have hlap :
          (∑ a : Fin 3,
            (hmJetComponent P u.val 2 (by omega) i (fun _ => a)) p) = 0 :=
        Finset.sum_eq_zero (fun a _ => hd a hp)
      simp only [hv hp, hu hp, hlap, neg_zero, sub_zero]
  · intro h i
    filter_upwards [h i] with p hfull
    intro hp
    exact hfull

end

end Schauder
