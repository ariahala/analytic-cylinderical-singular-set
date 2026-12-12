import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialIteration

/-! # Absorption of the stationary finite-difference recurrence -/

namespace Schauder.Analyticity
open Set Metric Module
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 2000
set_option maxHeartbeats 1800000
variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The manuscript's signed recurrence with a coefficient independent of the
step, together with its absorbed estimate on every interior cylinder. -/
def SimonWeakTranslationTrial.HasNestedDifferenceBound {b : ℝ} (T : SimonWeakTranslationTrial A k n s b)
    (α : ℝ≥0) (q P : ℝ) : Prop :=
  (∀ {r R : ℝ}, 1/2 ≤ r → r < R → R ≤ b → R ≤ 1 → ∀ (j : Fin n) (t : ℝ),
    0 < |t| → 8*|t| < R-r →
    let e : Vec n := EuclideanSpace.single j 1
    T.differenceNorm α t e r ≤ ENNReal.ofReal q * T.differenceNorm α t e R + ENNReal.ofReal (P/(R-r))) ∧
  (∀ {R d₀ : ℝ}, 1/2 ≤ R → 0 < d₀ → R+d₀ ≤ b → R+d₀ ≤ 1 → ∀ (j : Fin n) (t : ℝ),
    0 < |t| → |t| < d₀/32 →
    T.differenceNorm α t (EuclideanSpace.single j 1) R ≤ ENNReal.ofReal (32*(P/d₀)))

/-- Apply the common physical source estimate to Lemma 2.11 and absorb
the signed differences on the dyadic cylinders. -/
theorem ControlsTangentialDifferences.nested_of_source {α : ℝ≥0} {C : ℝ≥0}
    (hC : ControlsTangentialDifferences A k n s α C) {b : ℝ}
    (T : SimonWeakTranslationTrial A k n s b) (hc : T.HasCanonicalAngular)
    (sphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (fH : Point n → LinkSobolev A s) (f₀ : Point n → Vec d) (f₁ : Point n → ↥(linkDegreeOneSubspace A k))
    (sys : MinimalLinearSystemOn A k b T.height fH T.center f₀ T.label f₁)
    (hY : cylMinimalYOn A k α 1 (cylinder n b) fH f₀ f₁ < ⊤) {B μ L : ℝ}
    (hX : T.mixedSeminorm α ≤ ENNReal.ofReal B) (hB : 0 ≤ B) (hμ : 0 ≤ μ) (hL : 0 ≤ L)
    (hsmall : (C:ℝ)*μ ≤ 1/4)
    (hsrc : ∀ (j : Fin n) (t : ℝ), 0 < |t| → ∀ I : ℝ, ‖t • (EuclideanSpace.single j 1 : Vec n)‖ + I ≤ b →
      let e : Vec n := EuclideanSpace.single j 1
      cylMinimalYOn A k α 1 (cylinder n I)
        (tangentialDiffQuot t e fH) (tangentialDiffQuot t e f₀) (tangentialDiffQuot t e f₁) ≤
        ENNReal.ofReal μ * T.differenceNorm α t e I + ENNReal.ofReal L) :
    T.HasNestedDifferenceBound α ((C:ℝ)*μ) (2*B+(C:ℝ)*(B+L)) := by
  have hP : 2*B ≤ 2*B+(C:ℝ)*(B+L) := le_add_of_nonneg_right (mul_nonneg C.coe_nonneg (add_nonneg hB hL))
  have step {r R : ℝ} (hr : 1/2 ≤ r) (hrR : r < R) (hRb : R ≤ b) (hR : R ≤ 1)
      (j : Fin n) (t : ℝ) (ht : 0 < |t|) (hgap : 8*|t| < R-r) :=
    (hC.step T hc fH f₀ f₁ sys hY hX hL hB j t ht (hsrc j t ht) hr hrR hRb hR hgap).trans
      (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (le_add_of_nonneg_left (by positivity : 0 ≤ 2*B)) (sub_pos.mpr hrR).le)))
  refine ⟨fun hr hrR hRb hR j t ht hgap => step hr hrR hRb hR j t ht hgap,?_⟩
  intro R d₀ hR hd hfit h₁ j t ht htd
  apply T.differenceNorm_le_of_nested_step sphere α j hfit hd ht htd (mul_nonneg C.coe_nonneg hμ)
    hsmall hB hP hX
  intro r hr r' hr' hgap
  exact step (hR.trans hr.1) (by linarith only [hgap,ht]) (hr'.2.le.trans hfit)
    (hr'.2.le.trans h₁) j t ht hgap

end
end Schauder.Analyticity
