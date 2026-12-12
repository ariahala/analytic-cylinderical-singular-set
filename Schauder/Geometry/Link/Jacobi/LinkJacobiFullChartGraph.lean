import Schauder.Geometry.Link.Sobolev.LinkSobolevOperator
import Schauder.Geometry.Link.Sobolev.LinkSobolevCellSupport

namespace Schauder

open MeasureTheory
open scoped BigOperators InnerProductSpace

/-- The stored Jacobi graph holds on the full parameter space when the potential is extended by zero off each integration cell. -/
theorem has_jacobi_value_iff_ae_full_chart {l d r s : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (shift : ℝ) (hr : 2 ≤ r)
    (u : LinkSobolev A r) (v : LinkSobolev A s) :
    letI := Classical.propDecidable
    has_jacobi_value A shift hr u v ↔
      ∀ i : Fin A.count, ∀ᵐ p ∂(volume : Measure (Vec l)),
        let u₀ := (linkJetComponent A u 0 (Nat.zero_le _) i Fin.elim0) p
        let v₀ := (linkJetComponent A v 0 (Nat.zero_le _) i Fin.elim0) p
        let lap := ∑ a : Fin d, (linkJetComponent A u 2 hr i (fun _ => a)) p
        let potential := if hp : p ∈ A.integrationCell i then
          let x : (A.param i).source := ⟨p, hp.1⟩
          ∑ a : Fin d, ∑ b : Fin d,
            let B := linkSecondFormFrame A i x a b
            ⟪B, u₀⟫_ℝ • B
        else 0
        v₀ = -lap - potential - shift • u₀ := by
  unfold has_jacobi_value
  constructor
  · intro h i
    have hu₀ : ∀ᵐ p ∂(volume : Measure (Vec l)), p ∉ A.integrationCell i →
        (linkJetComponent A u 0 (Nat.zero_le _) i Fin.elim0) p = 0 :=
      ae_eq_zero_off_integrationCell_linkSobolev A u
        ⟨⟨0, Nat.lt_succ_of_le (Nat.zero_le r)⟩, (i, Fin.elim0)⟩
    have hv₀ : ∀ᵐ p ∂(volume : Measure (Vec l)), p ∉ A.integrationCell i →
        (linkJetComponent A v 0 (Nat.zero_le _) i Fin.elim0) p = 0 :=
      ae_eq_zero_off_integrationCell_linkSobolev A v
        ⟨⟨0, Nat.lt_succ_of_le (Nat.zero_le s)⟩, (i, Fin.elim0)⟩
    have hdiag : ∀ᵐ p ∂(volume : Measure (Vec l)), ∀ a : Fin d,
        p ∉ A.integrationCell i →
          (linkJetComponent A u 2 hr i (fun _ => a)) p = 0 := by
      apply ae_all_iff.mpr
      intro a
      exact ae_eq_zero_off_integrationCell_linkSobolev A u
        ⟨⟨2, Nat.lt_succ_of_le hr⟩, (i, fun _ => a)⟩
    filter_upwards [h i, hu₀, hv₀, hdiag] with p hcell hu hv hd
    by_cases hp : p ∈ A.integrationCell i
    · simpa only [dif_pos hp] using hcell hp
    · have hlap : (∑ a : Fin d, (linkJetComponent A u 2 hr i (fun _ => a)) p) = 0 :=
        Finset.sum_eq_zero (fun a _ => hd a hp)
      simp only [dif_neg hp, hv hp, hu hp, hlap, neg_zero, sub_zero, smul_zero]
  · intro h i
    filter_upwards [h i] with p hfull
    intro hp
    simpa only [dif_pos hp] using hfull

end Schauder
