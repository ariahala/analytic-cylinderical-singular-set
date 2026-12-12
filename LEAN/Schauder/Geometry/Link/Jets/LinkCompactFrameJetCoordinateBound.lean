import Schauder.Geometry.Link.Jets.LinkFrameJetUpperBound
import Schauder.Geometry.Link.Jets.LinkCompactSecondFrameJetUpperBound

namespace Schauder

open scoped BigOperators

noncomputable section

open private continuousAt_projectedChartCoeff_secondFrame
  from Schauder.Geometry.Link.Jets.LinkCompactSecondFrameJetUpperBound

theorem LinkAtlas.exists_norm_linkFrameJet_le_sum_chartJet_on_compact
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (i : Fin A.count) (K : Set (Vec l)) (hK : IsCompact K)
    (hKsource : K ⊆ (A.param i).source) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : SmoothNormalSection A) (p : Vec l), p ∈ K →
        ∀ a : Fin j → Fin d,
          ‖linkFrameJet (A.param i) u.val j a p‖ ≤
            C * ∑ I : Fin j → Fin l, ‖linkChartJet (A.param i) u.val j p I‖ := by
  classical
  let x := A.param i
  have hentry (e : Fin l × Fin d) :
      ∃ c : ℝ, 0 ≤ c ∧ ∀ p ∈ K, ‖projectedChartCoeff x p e.1 e.2‖ ≤ c := by
    let g (p : Vec l) : ℝ := ‖projectedChartCoeff x p e.1 e.2‖
    have hg : ContinuousOn g K := fun p hp =>
      (continuousAt_projectedChartCoeff_secondFrame A i
        (hKsource hp) e.1 e.2).norm.continuousWithinAt
    obtain ⟨b, hb⟩ := (hK.image_of_continuousOn hg).bddAbove
    refine ⟨max b 0, le_max_right _ _, ?_⟩
    intro p hp
    exact (hb (show g p ∈ g '' K from ⟨p, hp, rfl⟩)).trans (le_max_left _ _)
  choose c hc hcb using hentry
  have hbound : ∃ B : ℝ, 1 ≤ B ∧
      ∀ p ∈ K, ∀ (b : Fin l) (a : Fin d), ‖projectedChartCoeff x p b a‖ ≤ B := by
    by_cases h : Nonempty (Fin l × Fin d)
    · let S : ℝ := ∑ e : Fin l × Fin d, c e
      have hS : 0 ≤ S := Finset.sum_nonneg fun e _ => hc e
      refine ⟨1 + S, le_add_of_nonneg_right hS, ?_⟩
      intro p hp b a
      calc
        _ ≤ c (b, a) := hcb (b, a) p hp
        _ ≤ S := Finset.single_le_sum (fun e _ => hc e) (Finset.mem_univ (b, a))
        _ ≤ 1 + S := le_add_of_nonneg_left zero_le_one
    · refine ⟨1, le_rfl, ?_⟩
      intro p hp b a
      exact (h ⟨(b, a)⟩).elim
  obtain ⟨B, hB, hcoeff⟩ := hbound
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  refine ⟨B ^ j, pow_nonneg hB0 _, ?_⟩
  intro u p hp a
  have hprod (I : Fin j → Fin l) :
      (∏ b : Fin j, ‖projectedChartCoeff x p (I b) (a b)‖) ≤ B ^ j := by
    have h (s : Finset (Fin j)) :
        (∏ b ∈ s, ‖projectedChartCoeff x p (I b) (a b)‖) ≤ ∏ _ ∈ s, B := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty, le_rfl]
      | insert b s hb ih =>
        simp only [Finset.prod_insert hb]
        exact mul_le_mul (hcoeff p hp (I b) (a b)) ih
          (Finset.prod_nonneg fun c _ => norm_nonneg (projectedChartCoeff x p (I c) (a c))) hB0
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h Finset.univ
  change ‖∑ I : Fin j → Fin l,
      (∏ b : Fin j, projectedChartCoeff x p (I b) (a b)) •
        linkChartJet x u.val j p I‖ ≤
    B ^ j * ∑ I : Fin j → Fin l, ‖linkChartJet x u.val j p I‖
  calc
    _ ≤ ∑ I : Fin j → Fin l,
        ‖(∏ b : Fin j, projectedChartCoeff x p (I b) (a b)) •
          linkChartJet x u.val j p I‖ := norm_sum_le _ _
    _ ≤ ∑ I : Fin j → Fin l, B ^ j * ‖linkChartJet x u.val j p I‖ := by
      refine Finset.sum_le_sum fun I _ => ?_
      rw [norm_smul, norm_prod]
      exact mul_le_mul_of_nonneg_right (hprod I) (norm_nonneg _)
    _ = _ := by rw [Finset.mul_sum]

end

end Schauder
