import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighGradientRows
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighGradientRestriction
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighRegOneInjective
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighRegTraceSobolev
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighPotentialValue
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighElliptic

/-! # Recovery of a weak scalar derivative from its covector values -/

namespace Schauder.Analyticity

open MeasureTheory Module
open scoped BigOperators

noncomputable section

variable {l d s : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)

private theorem divergence_value_of_gradient (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (hm : 2 ≤ s)
    (g : LinkSobolev A (s+1)) (T : LinkTensorSobolev A 1 (s+1))
    (h : ∀ i, ∀ᵐ x ∂(volume : Measure (Vec l)), x ∈ A.integrationCell i →
      ∀ a : Fin 1 → Fin d, linkTensorValueComponent A T i a x = linkJetComponent A g 1 (by omega) i a x)
    (i : Fin A.count) :
    linkJetComponent A (traceLinkTensorCLM A hs s (covectorDerivativeCLM A hs s T)) 0
        (Nat.zero_le s) i Fin.elim0 =
      ∑ a : Fin d, linkJetComponent A g 2 (by omega) i (fun _ => a) := by
  let g₂ := lowerLinkSobolevCLM A (show 2 ≤ s+1 by omega) g
  let V := lowerLinkTensorSobolevCLM A 1 (show 1 ≤ s+1 by omega) T
  let W := linkTensorDerivativeCLM A hs 1 1 g₂
  have hzero (i : Fin A.count) (c : Fin d) : ∀ᵐ x ∂(volume : Measure (Vec l)), x ∈ A.integrationCell i →
      linkTensorValueComponent A (V-W) i (fun _ => c) x = 0 := by
    let row (z : LinkTensorSobolev A 1 1) := linkTensorValueComponent A z i (fun _ => c)
    filter_upwards [Lp.coeFn_sub (row V) (row W),h i] with x hsub hx
    intro hcell
    have he : row (V-W) = row V - row W := rfl
    change row (V-W) x = 0
    rw [he,hsub]
    exact sub_eq_zero.mpr (hx hcell (fun _ => c))
  rw [linkJetComponent_traceLinkTensorCLM]
  apply Finset.sum_congr rfl
  intro a _
  have he := covector_firstRows_eq_zero_of_value_eq_zero A hs (V-W) hzero i (fun _ => a)
  change V.val ⟨⟨1,by decide⟩,i,fun _ => a⟩ - W.val ⟨⟨1,by decide⟩,i,fun _ => a⟩ = 0 at he
  exact sub_eq_zero.mp he

/-- A covector whose values agree with the gradient raises the angular scalar
order by one. The lift is bounded and linear in both data. -/
theorem exists_weakHighGradientLift (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (hm₂ : 2 ≤ s)
    (hm : finrank ℝ (Vec l) < 2*(s:ℝ)) :
    ∃ G : (LinkSobolev A (s+1) × LinkTensorSobolev A 1 (s+1)) →L[ℝ] LinkSobolev A (s+2),
      ∀ g T, (∀ i, ∀ᵐ x ∂(volume : Measure (Vec l)), x ∈ A.integrationCell i →
        ∀ a : Fin 1 → Fin d, linkTensorValueComponent A T i a x = linkJetComponent A g 1 (by omega) i a x) →
        lowerLinkSobolevCLM A (Nat.le_succ (s+1)) (G (g,T)) = g := by
  obtain ⟨P,hP⟩ := exists_weakJacobiPotential A hs hm
  obtain ⟨K,hK⟩ := exists_weakJacobiEllipticLift A hs s hm₂
  let E := LinkSobolev A (s+1)
  let F := LinkTensorSobolev A 1 (s+1)
  let L := lowerLinkSobolevCLM A (Nat.le_succ s)
  let B := L.comp (ContinuousLinearMap.fst ℝ E F)
  let Δ := (traceLinkTensorCLM A hs s).comp ((covectorDerivativeCLM A hs s).comp (ContinuousLinearMap.snd ℝ E F))
  let G := K.comp (B.prod (-Δ - P.comp B))
  refine ⟨G,?_⟩
  intro g T h
  apply lowerLinkSobolevCLM_injective A hs (Nat.le_succ s)
  let z := Δ (g,T)
  let u := L g
  change lowerLinkSobolevCLM A (show s ≤ s+2 by omega) (K (u,-z-P u)) = u
  apply hK
  intro i
  let J (w : LinkSobolev A s) := linkJetComponent A w 0 (Nat.zero_le s) i Fin.elim0
  let f (a : Fin d) := linkJetComponent A g 2 (by omega) i (fun _ => a)
  have htrace : J z = ∑ a, f a := divergence_value_of_gradient A hs hm₂ g T h i
  have htr : ∀ᵐ x ∂(volume : Measure (Vec l)), J z x = ∑ a, f a x := by
    rw [htrace]
    exact Lp.coeFn_fun_finsetSum Finset.univ f
  have he : J (-z-P u) = -J z - J (P u) := rfl
  filter_upwards [hP u i,htr,Lp.coeFn_sub (-J z) (J (P u)),Lp.coeFn_neg (J z)]
    with x hpot hΔ hsub hneg
  intro hcell
  specialize hpot hcell
  rw [linkJacobiPotentialChart_apply A i ⟨x,hcell.1⟩] at hpot
  change J (-z-P u) x = -_ - _ - (0:ℝ) • _
  rw [he,hsub]
  simp only [Pi.sub_apply]
  rw [hneg]
  simp only [Pi.neg_apply,zero_smul,sub_zero]
  exact congrArg₂ (fun v w : Vec d => -v-w) hΔ hpot

end
end Schauder.Analyticity
