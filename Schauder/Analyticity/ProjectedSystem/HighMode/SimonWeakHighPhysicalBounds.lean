import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighStrongBounds
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighHeightLift
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighMixedGradient
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighGradientLift
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationTrialSourceNorm

/-! # The physical high source of Proposition 2.9 on the weak mixed space -/

namespace Schauder.Analyticity
open Module Set
open scoped ENNReal NNReal
noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

open private weakHighSource_fullOrder_of_angular_lifts from Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighStrongBounds
set_option maxHeartbeats 2500000
set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 768
set_option cleanup.letToHave false

/-- Every sufficiently small weak mixed-space triple has an angular `H^s` high
source characterized by the first variation of its physical area. Its cylindrical
Hölder norm is quadratic in the original mixed seminorm. Two such triples obey
the difference estimate at the same angular order, uniformly in the base radius. -/
theorem HasSimonGaugeModelGeometry.exists_weakHighSource_quadratic_and_difference
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (D : AnnularChartCover A) (hU : IsOpen U) (h0 : 0 ∈ U) (hv : v 0 = 0)
    (hk₂ : 2 ≤ k) (hk : k = l+1) (hmin : is_minimal_spherical_link A)
    (hint : DegreeOneIntegrable A k) (hm : (finrank ℝ (Vec l) : ℝ) / 2 + 2 < (s : ℝ)) :
    ∃ Q : {R : ℝ} → SimonWeakTranslationTrial A k n s R → Point n → LinkSobolev A s,
      ∃ C δ : ℝ≥0, 0 < C ∧ 0 < δ ∧
      (∀ (α : ℝ≥0) {R : ℝ} (T : SimonWeakTranslationTrial A k n s R),
        T.mixedSeminorm α < (δ : ℝ≥0∞) →
        (∀ p ∈ cylinder n R, is_high_link_section A k (Q T p) ∧
          T.IsPhysicalHighSource hs D v hk hm p (lowerLinkJet A (Nat.zero_le s) (Q T p))) ∧
        cylHolder α R (Q T) ≤ (C : ℝ≥0∞) * (T.mixedSeminorm α)^2) ∧
      ∀ (α : ℝ≥0) {R : ℝ} (T S : SimonWeakTranslationTrial A k n s R),
        T.mixedSeminorm α < (δ : ℝ≥0∞) → S.mixedSeminorm α < (δ : ℝ≥0∞) →
        cylHolder α R (fun p => Q T p - Q S p) ≤ (C : ℝ≥0∞) *
          (T.mixedSeminorm α + S.mixedSeminorm α) * T.mixedDifference S α := by
  have hs₃ : 3 ≤ s := by
    by_contra! he
    have he' : (s : ℝ) ≤ 2 := by exact_mod_cast (show s ≤ 2 by omega)
    have hdim : 0 ≤ (finrank ℝ (Vec l) : ℝ) := by positivity
    linarith only [he',hm,hdim]
  obtain ⟨t,rfl⟩ : ∃ t : ℕ, s = t+3 := ⟨s-3,by omega⟩
  have h₁ : (finrank ℝ (Vec l) : ℝ) < 2*((t+1:ℕ):ℝ) := by have hdim := hm; push_cast at hdim ⊢; linarith only [hdim]
  have h₂ : (finrank ℝ (Vec l) : ℝ) < 2*((t+2:ℕ):ℝ) := by have hdim := hm; push_cast at hdim ⊢; linarith only [hdim]
  have h₃ : (finrank ℝ (Vec l) : ℝ) < 2*((t+3:ℕ):ℝ) := by have hdim := hm; push_cast at hdim ⊢; linarith only [hdim]
  obtain ⟨L,hL⟩ := exists_weakHighDividedLift A hs (by omega : 2 ≤ t+3) h₃
  obtain ⟨G,hG⟩ := exists_weakHighGradientLift A hs (by omega : 2 ≤ t+2) h₂
  obtain ⟨V,K,hK,r,hr,h⟩ := weakHighSource_fullOrder_of_angular_lifts hg chart D hU h0 hv
    hk₂ hk hmin hint h₁ L G hL (fun T p hp j => hG _ _ (T.mixedHessian_gradient_value (by omega) hp j))
  let C : ℝ≥0 := ⟨K+1,by positivity⟩
  let δ : ℝ≥0 := ⟨r,hr.le⟩
  have hC : 0 < C := by change 0 < K+1; positivity
  have hKC : K ≤ (C : ℝ) := by change K ≤ K+1; linarith
  have estimates (α : ℝ≥0) {R : ℝ} (T S : SimonWeakTranslationTrial A k n (t+3) R)
      (ht : T.mixedSeminorm α < δ) (hs' : S.mixedSeminorm α < δ) :
      cylHolder α R (V T) ≤ (C : ℝ≥0∞) * (T.mixedSeminorm α)^2 ∧
      cylHolder α R (fun p => V T p - V S p) ≤ (C : ℝ≥0∞) *
        (T.mixedSeminorm α + S.mixedSeminorm α) * T.mixedDifference S α := by
    apply source_estimates_of_mixedBallBounds (fun W => W.mixedSeminorm α)
      (fun W W' => W.mixedDifference W' α) (fun W => W.mixedDifference_self α) (fun W => V W)
      C δ hC _ T S ht hs'
    intro W W' B Δ hb hw hw' hd
    obtain ⟨hsize,hdiff,_⟩ := h α W W' B Δ hb hw hw' hd
    constructor
    · apply hsize.trans
      calc
        _ ≤ ENNReal.ofReal ((C * B^2 : ℝ≥0) : ℝ) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hKC (sq_nonneg (B:ℝ)))
        _ = ((C * B^2 : ℝ≥0) : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
        _ = _ := by simp
    · apply hdiff.trans
      calc
        _ ≤ ENNReal.ofReal ((C * B * Δ : ℝ≥0) : ℝ) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKC B.2) Δ.2)
        _ = ((C * B * Δ : ℝ≥0) : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
        _ = _ := by simp
  refine ⟨V,C,δ,hC,hr,?_,fun α _ T S ht hs' => (estimates α T S ht hs').2⟩
  intro α R T ht
  refine ⟨?_,(estimates α T T ht ht).1⟩
  let B := (T.mixedSeminorm α).toNNReal
  have he : (B : ℝ≥0∞) = T.mixedSeminorm α :=
    ENNReal.coe_toNNReal (ht.trans ENNReal.coe_lt_top).ne
  have hb : B < δ := ENNReal.coe_lt_coe.mp (he.trans_lt ht)
  intro p hp
  have hpQ := (h α T T B 0 hb he.ge he.ge (by rw [T.mixedDifference_self]; simp)).2.2 p hp
  exact ⟨(simonModel_high_iff_orthogonal A _).mpr hpQ.1.2,hpQ⟩

end
end Schauder.Analyticity
