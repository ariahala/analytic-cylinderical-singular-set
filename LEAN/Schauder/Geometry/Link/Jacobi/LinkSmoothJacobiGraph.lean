import Schauder.Geometry.Link.Sobolev.LinkSmoothSobolevRealization
import Schauder.Geometry.Link.Jacobi.LinkJacobi

/-! Smooth representatives satisfy the stored chart Jacobi graph. -/

namespace Schauder

open MeasureTheory
open scoped InnerProductSpace

/-- A pointwise Jacobi equation gives the same equation in the weighted
components of the completed Sobolev jets. -/
theorem has_jacobi_value_smoothLinkSobolev {l d r s : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (shift : ℝ) (hr : 2 ≤ r)
    (u v : SmoothNormalSection A)
    (h : ∀ (i : Fin A.count) (p : (A.param i).source), (v.val ((A.param i) p.val)).val =
      (-shift) • (u.val ((A.param i) p.val)).val - linkJacobiAt A u i p) :
    has_jacobi_value A shift hr (smoothLinkSobolev A hsphere r u) (smoothLinkSobolev A hsphere s v) := by
  intro i
  let t₂ : Fin d → LinkJetIndex A r := fun a => ⟨⟨2, by omega⟩, i, fun _ => a⟩
  let t₀ : LinkJetIndex A r := ⟨⟨0, Nat.zero_lt_succ r⟩, i, Fin.elim0⟩
  let t₁ : LinkJetIndex A s := ⟨⟨0, Nat.zero_lt_succ s⟩, i, Fin.elim0⟩
  let uᵣ := smoothLinkSobolev A hsphere r u
  let vₛ := smoothLinkSobolev A hsphere s v
  have h₂ := ae_all_iff.mpr (fun a : Fin d => ae_smoothLinkSobolev A hsphere u (t₂ a))
  filter_upwards [h₂, ae_smoothLinkSobolev A hsphere u t₀, ae_smoothLinkSobolev A hsphere v t₁]
    with p hp₂ hp₀ hp₁
  intro hp
  let w := Real.sqrt (Real.sqrt (linkChartMetric (A.param i) p).det)
  let b := (u.val ((A.param i) p)).val
  let c := (v.val ((A.param i) p)).val
  have hv₀ : (uᵣ.val t₀) p = w • b := by
    rw [show (uᵣ.val t₀) p = _ from hp₀]
    simp [weightedJetComponent, t₀, Set.indicator_of_mem hp, linkFrameJet, w, b, linkChartJet]
  have hv₁ : (vₛ.val t₁) p = w • c := by
    rw [show (vₛ.val t₁) p = _ from hp₁]
    simp [weightedJetComponent, t₁, Set.indicator_of_mem hp, linkFrameJet, w, c, linkChartJet]
  have hv₂ (a : Fin d) : (uᵣ.val (t₂ a)) p = w • linkFrameJet (A.param i) u.val 2 (fun _ => a) p := by
    rw [show (uᵣ.val (t₂ a)) p = _ from hp₂ a]
    simp only [weightedJetComponent, t₂, Set.indicator_of_mem hp, w]
  let B : Fin d → Fin d → Vec d := linkSecondFormFrame A i ⟨p, hp.1⟩
  change (vₛ.val t₁) p = -(∑ a, (uᵣ.val (t₂ a)) p) -
    (∑ a, ∑ j, ⟪B a j, (uᵣ.val t₀) p⟫_ℝ • B a j) - shift • (uᵣ.val t₀) p
  rw [hv₁, hv₀]
  simp_rw [hv₂, real_inner_smul_right, mul_smul, ← Finset.smul_sum, ← smul_neg, ← smul_sub]
  have he := h i ⟨p, hp.1⟩
  change c = (-shift) • b - ((∑ a, linkFrameJet (A.param i) u.val 2 (fun _ => a) p) +
    ∑ a, ∑ j, ⟪B a j, b⟫_ℝ • B a j) at he
  rw [he, smul_comm shift w, ← smul_sub]
  congr 1
  rw [neg_smul]
  abel

end Schauder
