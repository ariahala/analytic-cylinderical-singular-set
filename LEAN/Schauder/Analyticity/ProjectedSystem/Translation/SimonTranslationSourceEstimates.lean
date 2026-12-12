import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceBounds
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationTrialSourceNorm

/-! # The translation component of the nonlinear source estimates -/
namespace Schauder.Analyticity

open Module Set
open scoped ENNReal NNReal
noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

/-- The two nonlinear bounds of Proposition 2.9 for the signed physical
translation source. The constants are uniform in the cylinder radius, Hölder
exponent and pair of smooth admissible triples. The cover may in particular
be the one used by the stationary Simon witness. -/
theorem HasSimonGaugeModelGeometry.exists_translationSource_quadratic_and_difference
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (chart : NormalizedLinkChart A k) (D : AnnularChartCover A) (hk : k=l+1)
    (hl : 0 < l) (hc : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (horder : 2 ≤ s) (hm : finrank ℝ (Vec l) < 2*(s:ℝ)) :
    ∃ C δ : ℝ≥0, 0 < C ∧ 0 < δ ∧ ∀ (α : ℝ≥0) {R : ℝ} (T S : SimonTranslationTrial A hs k n R),
      T.mixedSeminorm s α < (δ : ℝ≥0∞) → S.mixedSeminorm s α < (δ : ℝ≥0∞) →
      let Q (W : SimonTranslationTrial A hs k n R) := simonTranslationSource A hs D v hk hl hc W.center W.label W.field
      cylHolder α R (Q T) ≤ (C : ℝ≥0∞) * (T.mixedSeminorm s α)^2 ∧
      cylHolder α R (fun p => Q T p - Q S p) ≤
        (C : ℝ≥0∞) * (T.mixedSeminorm s α + S.mixedSeminorm s α) * T.mixedDifference S s α := by
  obtain ⟨K,hK,r,hr,h⟩ := hg.exists_translationSource_mixedBounds hU h₀ hv chart D hk hl hc hint horder hm
  let C : ℝ≥0 := ⟨K+1,by positivity⟩
  let δ : ℝ≥0 := ⟨r,hr.le⟩
  have hC : 0 < C := by change 0 < K+1; positivity
  have hKC : K ≤ (C : ℝ) := by change K ≤ K+1; linarith
  refine ⟨C,δ,hC,hr,?_⟩
  intro α R T S hT hS Q
  apply SimonTranslationTrial.source_estimates_of_ball_bounds Q C δ hC _ T S hT hS
  intro W W' B Δ hb hw hw' hd
  obtain ⟨hsize,hdiff⟩ := h α W W' B Δ hb hw hw' hd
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

end
end Schauder.Analyticity
