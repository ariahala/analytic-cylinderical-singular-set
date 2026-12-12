import Schauder.Analyticity.Deduction.TangentCylinderRecovery.LinkNormalizedFamilyMomentVelocity
import Schauder.Geometry.Link.Spectral.LinkExceptionalTranslations

/-! Continuity of the model trial normal derivative on angular charts. -/

namespace Schauder.Analyticity

open ContinuousLinearMap Set
open scoped ContDiff NNReal

variable {l d : ℕ} {Γ : Set (Vec d)}
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The expected normal derivative at the model intersection, as an operator
on trial translation and link velocity. The angular-bundle projection uses
the moving reference angle, and the link velocity is multiplied by the
prescribed radius. -/
noncomputable def unitAnnulusGaugeModelTrialNormalL (A : LinkAtlas l Γ)
    (i : Fin A.count) (Θ : B × Vec l → Vec d) (x : ℝ × Vec l) :
    Vec d × B →L[ℝ] Vec d :=
  -((sphericalNormalFiber Γ (A.param i x.2)).starProjection.comp (fst ℝ (Vec d) B)) -
    x.1 • (((fderiv ℝ Θ (0, x.2)).comp (inl ℝ B (Vec l))).comp (snd ℝ (Vec d) B))

theorem unitAnnulusGaugeModelTrialNormalL_apply (A : LinkAtlas l Γ)
    (i : Fin A.count) (Θ : B × Vec l → Vec d) (r : ℝ) (p : Vec l) (w : Vec d × B) :
    unitAnnulusGaugeModelTrialNormalL A i Θ (r, p) w =
      -(sphericalNormalFiber Γ (A.param i p)).starProjection w.1 -
        r • (fderiv ℝ Θ (0, p)) (w.2, 0) :=
  rfl

/-- The trial normal derivative of the model is continuous in the radius
and angular chart coordinate in operator norm. -/
theorem continuousAt_unitAnnulusGaugeModelTrialNormalL (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) (Θ : B × Vec l → Vec d)
    {U : Set B} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hΘ : ContDiffOn ℝ ∞ Θ (U ×ˢ (A.param i).source))
    (r : ℝ) {p : Vec l} (hp : p ∈ (A.param i).source) :
    ContinuousAt (unitAnnulusGaugeModelTrialNormalL A i Θ) (r, p) := by
  let P (x : ℝ × Vec l) := (sphericalNormalFiber Γ (A.param i x.2)).starProjection
  have hP : ContinuousAt P (r, p) :=
    (A.contDiffAt_sphericalNormalProjection hsphere hp 0).continuousAt.comp_of_eq
      continuousAt_snd rfl
  have hp₀ : (0, p) ∈ U ×ˢ (A.param i).source := ⟨h0, hp⟩
  have hΘ₀ : ContDiffAt ℝ ∞ Θ (0, p) :=
    (hΘ _ hp₀).contDiffAt ((hU.prod (A.param i).open_source).mem_nhds hp₀)
  have hD : ContinuousAt (fun x : ℝ × Vec l => fderiv ℝ Θ (0, x.2)) (r, p) :=
    (hΘ₀.continuousAt_fderiv (by simp)).comp_of_eq
      (continuousAt_const.prodMk continuousAt_snd) rfl
  unfold unitAnnulusGaugeModelTrialNormalL
  exact (hP.clm_comp continuousAt_const).neg.sub
    (continuousAt_fst.smul ((hD.clm_comp continuousAt_const).clm_comp continuousAt_const))

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- The model trial operator for the normalized link family acts by the
projected translation and a smooth degree-one representative of the label
velocity. One representative works on every angular chart. -/
theorem exists_smoothModelLinkVelocity_for_unitAnnulusGaugeModelTrialNormalL
    {A : LinkAtlas l Γ} {α : ℝ≥0}
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (k : ℕ) (hα : α ≤ 1) (V : ↥(linkDegreeOneSubspace A k) → linkNormalHolderHeightSpace C α)
    (hzero : holderHeightSection C (V 0) = 0)
    (hV : HasFDerivAt V (linkDegreeOneHolderInclusion C hsphere k hα) 0)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hΘ : ∀ i : Fin A.count, ContDiffOn ℝ ∞
      (fun z : ↥(linkDegreeOneSubspace A k) × Vec l =>
        linkDirection (holderHeightSection C (V z.1)) (A.param i z.2))
      (U ×ˢ (A.param i).source))
    (w : Vec d × ↥(linkDegreeOneSubspace A k)) :
    ∃ v : SmoothNormalSection A,
      satisfies_link_eigen_equation A ((k : ℝ) - 1) v ∧ normalizedLinkParameter A k v w.2 ∧
        ∀ (i : Fin A.count) (p : Vec l), p ∈ (A.param i).source → ∀ r : ℝ,
          unitAnnulusGaugeModelTrialNormalL A i
              (fun z => linkDirection (holderHeightSection C (V z.1)) (A.param i z.2)) (r, p) w =
            (-(linkTranslationSection A hsphere w.1).val (A.param i p) -
              r • v.val (A.param i p)).val := by
  obtain ⟨v, hEig, hParam, hVelocity, _⟩ := exists_smooth_modelLinkVelocity C hsphere k hα V hzero hV w.2
  refine ⟨v, hEig, hParam, ?_⟩
  intro i p hp r
  let : ContinuousSMul ℝ (↥(linkDegreeOneSubspace A k) × Vec l) := Prod.continuousSMul
  let Θ (z : ↥(linkDegreeOneSubspace A k) × Vec l) :=
    linkDirection (holderHeightSection C (V z.1)) (A.param i z.2)
  have hΘ₀ : ContDiffAt ℝ ∞ Θ (0, p) :=
    (hΘ i (0, p) ⟨h0, hp⟩).contDiffAt ((hU.prod (A.param i).open_source).mem_nhds ⟨h0, hp⟩)
  have hline : HasDerivAt (fun t : ℝ => (t • w.2, p)) (w.2, 0) 0 := by
    have hfirst : HasDerivAt (fun t : ℝ => t • w.2) w.2 0 := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const w.2
    exact hfirst.prodMk (hasDerivAt_const (0 : ℝ) p)
  have hpath := (hΘ₀.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    hline (Prod.ext (zero_smul ℝ w.2).symm rfl)
  have htrial : (fderiv ℝ Θ (0, p)) (w.2, 0) = (v.val (A.param i p)).val :=
    hpath.unique (hVelocity (A.param i p))
  change unitAnnulusGaugeModelTrialNormalL A i Θ (r, p) w = _
  rw [unitAnnulusGaugeModelTrialNormalL_apply, htrial]
  rfl

end Schauder.Analyticity
