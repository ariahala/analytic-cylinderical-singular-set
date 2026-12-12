import Schauder.Geometry.Link.Sobolev.LinkSobolevCellSupport

namespace Schauder

theorem lowerLinkJet_eq_of_has_jacobi_value {l d r s t : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) {shift : ℝ} (hr : 2 ≤ r)
    {u : LinkSobolev A r} {v : LinkSobolev A s} {w : LinkSobolev A t}
    (hv : has_jacobi_value A shift hr u v)
    (hw : has_jacobi_value A shift hr u w) :
    lowerLinkJet A (Nat.zero_le s) v = lowerLinkJet A (Nat.zero_le t) w := by
  unfold lowerLinkJet
  apply congrArg (WithLp.toLp 2)
  funext j
  rcases j with ⟨j, i, a⟩
  have hj : j = (0 : Fin 1) := by
    apply Fin.ext
    change j.val = 0
    have hjlt : j.val < 1 := j.isLt
    omega
  subst j
  have ha : a = (Fin.elim0 : Fin 0 → Fin d) := by
    funext b
    exact Fin.elim0 b
  subst a
  change linkJetComponent A v 0 (Nat.zero_le s) i Fin.elim0 =
    linkJetComponent A w 0 (Nat.zero_le t) i Fin.elim0
  apply MeasureTheory.Lp.ext
  unfold has_jacobi_value at hv hw
  have hvOff := ae_eq_zero_off_integrationCell_linkSobolev A v
    ⟨⟨0, Nat.zero_lt_succ s⟩, (i, Fin.elim0)⟩
  have hwOff := ae_eq_zero_off_integrationCell_linkSobolev A w
    ⟨⟨0, Nat.zero_lt_succ t⟩, (i, Fin.elim0)⟩
  filter_upwards [hv i, hw i, hvOff, hwOff] with p hvOn hwOn hvZero hwZero
  by_cases hp : p ∈ A.integrationCell i
  · exact (hvOn hp).trans (hwOn hp).symm
  · exact (hvZero hp).trans (hwZero hp).symm

end Schauder
