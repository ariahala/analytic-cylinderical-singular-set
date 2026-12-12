import Schauder.Geometry.Link.Sobolev.LinkSobolevRestriction

namespace Schauder

theorem has_jacobi_value_iff_lower_orders
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (shift : ℝ)
    {r s : ℕ} (hr : 2 ≤ r) (u : LinkSobolev A r) (v : LinkSobolev A s) :
    has_jacobi_value A shift hr u v ↔
      has_jacobi_value A shift (show 2 ≤ 2 by decide)
        (lowerLinkSobolevCLM A hr u)
        (lowerLinkSobolevCLM A (Nat.zero_le s) v) := by
  have component_eq {t m : ℕ} (h : t ≤ m) (w : LinkSobolev A m)
      (j : ℕ) (hj : j ≤ t) (i : Fin A.count) (a : Fin j → Fin d) :
      linkJetComponent A (lowerLinkSobolevCLM A h w) j hj i a =
        linkJetComponent A w j (hj.trans h) i a := by
    simp only [linkJetComponent, lowerLinkSobolevCLM_val, lowerLinkJet] <;> rfl
  have hinput := fun i : Fin A.count =>
    component_eq hr u 0 (Nat.zero_le 2) i Fin.elim0
  have hsecond := fun (i : Fin A.count) (a : Fin 2 → Fin d) =>
    component_eq hr u 2 (le_refl 2) i a
  have houtput := fun i : Fin A.count =>
    component_eq (Nat.zero_le s) v 0 (Nat.zero_le 0) i Fin.elim0
  simp only [has_jacobi_value, hinput, hsecond, houtput]

end Schauder
