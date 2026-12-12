import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeMoments

/-! The model isomorphism for the translation and degree-one gauge moments. -/

namespace Schauder.Analyticity

open ContinuousLinearMap

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The diagonal differential of the annular gauge moments at the model cone. -/
noncomputable def unitAnnulusGaugeModelL
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) (r : ℝ) :
    (Vec d × ↥(linkDegreeOneSubspace A k)) →L[ℝ]
      (↥(unitAnnulusTranslationMomentSubspace A hsphere) × ↥(linkDegreeOneSubspace A k)) :=
  let E₁ := ↥(linkDegreeOneSubspace A k)
  let L₀ := (linkTranslationJetLinear A hsphere).rangeRestrict.toContinuousLinearMap
  ((-L₀).comp (fst ℝ (Vec d) E₁)).prod (-(r • snd ℝ (Vec d) E₁))

@[simp]
theorem unitAnnulusGaugeModelL_apply
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) (r : ℝ)
    (t : Vec d × ↥(linkDegreeOneSubspace A k)) :
    unitAnnulusGaugeModelL A hsphere k r t =
      (-((linkTranslationJetLinear A hsphere).rangeRestrict t.1), -(r • t.2)) :=
  rfl

/-- At positive radius the model gauge differential is bijective when the
normal parts of ambient translations detect every translation. -/
theorem unitAnnulusGaugeModelL_bijective
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) (r : ℝ)
    (htranslation : Function.Injective (linkTranslationJetLinear A hsphere)) (hr : 0 < r) :
    Function.Bijective (unitAnnulusGaugeModelL A hsphere k r) := by
  let L := linkTranslationJetLinear A hsphere
  let E₁ := ↥(linkDegreeOneSubspace A k)
  constructor
  · intro x y h
    simp only [unitAnnulusGaugeModelL_apply] at h
    have h₀ : -(L.rangeRestrict x.1) = -(L.rangeRestrict y.1) := congrArg Prod.fst h
    have h₁ : -(r • x.2) = -(r • y.2) := congrArg Prod.snd h
    have h₀' : L.rangeRestrict x.1 = L.rangeRestrict y.1 := neg_injective h₀
    have hfirst : x.1 = y.1 :=
      htranslation (congrArg (fun z : ↥(unitAnnulusTranslationMomentSubspace A hsphere) => z.val) h₀')
    have hsecond := congrArg (fun w : E₁ => r⁻¹ • w) (neg_injective h₁)
    exact Prod.ext hfirst (by simpa only [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] using hsecond)
  · rintro ⟨u, v⟩
    obtain ⟨a, ha⟩ := L.surjective_rangeRestrict (-u)
    refine ⟨(a, -(r⁻¹ • v)), ?_⟩
    change (-(L.rangeRestrict a), -(r • -(r⁻¹ • v))) = (u, v)
    rw [ha, neg_neg, smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

/-- The linear isomorphism for the two model gauge moments. -/
noncomputable def unitAnnulusGaugeModelEquiv
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) (r : ℝ)
    (htranslation : Function.Injective (linkTranslationJetLinear A hsphere)) (hr : 0 < r) :
    (Vec d × ↥(linkDegreeOneSubspace A k)) ≃L[ℝ]
      (↥(unitAnnulusTranslationMomentSubspace A hsphere) × ↥(linkDegreeOneSubspace A k)) :=
  let h := unitAnnulusGaugeModelL_bijective A hsphere k r htranslation hr
  ContinuousLinearEquiv.ofBijective (unitAnnulusGaugeModelL A hsphere k r)
    (LinearMap.ker_eq_bot.mpr h.1) (LinearMap.range_eq_top.mpr h.2)

@[simp]
theorem unitAnnulusGaugeModelEquiv_toContinuousLinearMap
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) (r : ℝ)
    (htranslation : Function.Injective (linkTranslationJetLinear A hsphere)) (hr : 0 < r) :
    (unitAnnulusGaugeModelEquiv A hsphere k r htranslation hr).toContinuousLinearMap =
      unitAnnulusGaugeModelL A hsphere k r := by
  unfold unitAnnulusGaugeModelEquiv
  exact ContinuousLinearEquiv.coe_ofBijective _ _ _

@[simp]
theorem unitAnnulusGaugeModelEquiv_apply
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) (r : ℝ)
    (htranslation : Function.Injective (linkTranslationJetLinear A hsphere)) (hr : 0 < r)
    (t : Vec d × ↥(linkDegreeOneSubspace A k)) :
    unitAnnulusGaugeModelEquiv A hsphere k r htranslation hr t =
      (-((linkTranslationJetLinear A hsphere).rangeRestrict t.1), -(r • t.2)) :=
  rfl

/-- The inverse degree-one block scales by the negative reciprocal radius. -/
theorem unitAnnulusGaugeModelEquiv_symm_snd
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) (r : ℝ)
    (htranslation : Function.Injective (linkTranslationJetLinear A hsphere)) (hr : 0 < r)
    (z : ↥(unitAnnulusTranslationMomentSubspace A hsphere) × ↥(linkDegreeOneSubspace A k)) :
    ((unitAnnulusGaugeModelEquiv A hsphere k r htranslation hr).symm z).2 = -(r⁻¹ • z.2) := by
  let E₁ := ↥(linkDegreeOneSubspace A k)
  let L := unitAnnulusGaugeModelEquiv A hsphere k r htranslation hr
  have h := L.apply_symm_apply z
  change unitAnnulusGaugeModelEquiv A hsphere k r htranslation hr (L.symm z) = z at h
  rw [unitAnnulusGaugeModelEquiv_apply] at h
  have h' : -(r • (L.symm z).2) = z.2 := congrArg Prod.snd h
  have hInv := congrArg (fun v : E₁ => -(r⁻¹ • v)) h'
  simpa only [smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hr.ne', one_smul] using hInv

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 90000 in
/-- Above a positive lower bound for the radius, the model gauge inverses
have a common operator norm bound given by the unit-radius inverse and
the reciprocal of the lower bound. -/
theorem unitAnnulusGaugeModelEquiv_inverse_norm_le
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ)
    (htranslation : Function.Injective (linkTranslationJetLinear A hsphere))
    {rMin r : ℝ} (hMin : 0 < rMin) (hR : rMin ≤ r) :
    ‖(unitAnnulusGaugeModelEquiv A hsphere k r htranslation (hMin.trans_le hR)).symm.toContinuousLinearMap‖ ≤
      max ‖(unitAnnulusGaugeModelEquiv A hsphere k 1 htranslation zero_lt_one).symm.toContinuousLinearMap‖
        rMin⁻¹ := by
  let E₀ := ↥(unitAnnulusTranslationMomentSubspace A hsphere)
  let I₀ := linkTranslationJetLinear A hsphere
  let hr := hMin.trans_le hR
  let L := unitAnnulusGaugeModelEquiv A hsphere k r htranslation hr
  let L₁ := unitAnnulusGaugeModelEquiv A hsphere k 1 htranslation zero_lt_one
  let C := ‖L₁.symm.toContinuousLinearMap‖
  let M := max C rMin⁻¹
  have hC : 0 ≤ C := norm_nonneg L₁.symm.toContinuousLinearMap
  have hM : 0 ≤ M := hC.trans (le_max_left C rMin⁻¹)
  change ‖L.symm.toContinuousLinearMap‖ ≤ M
  refine ContinuousLinearMap.opNorm_le_bound _ hM ?_
  intro z
  let w := L.symm z
  let w₁ := L₁.symm z
  have hw := L.apply_symm_apply z
  have hw₁ := L₁.apply_symm_apply z
  change unitAnnulusGaugeModelEquiv A hsphere k r htranslation hr w = z at hw
  change unitAnnulusGaugeModelEquiv A hsphere k 1 htranslation zero_lt_one w₁ = z at hw₁
  rw [unitAnnulusGaugeModelEquiv_apply] at hw hw₁
  have h₀ : -(I₀.rangeRestrict w.1) = -(I₀.rangeRestrict w₁.1) :=
    (congrArg Prod.fst hw).trans (congrArg Prod.fst hw₁).symm
  have h₀' : I₀.rangeRestrict w.1 = I₀.rangeRestrict w₁.1 := neg_injective h₀
  have hfirst : w.1 = w₁.1 :=
    htranslation (congrArg (fun v : E₀ => v.val) h₀')
  have hfirstBound : ‖w.1‖ ≤ M * ‖z‖ := by
    rw [hfirst]
    exact (norm_fst_le w₁).trans (L₁.symm.toContinuousLinearMap.le_of_opNorm_le (le_max_left C _) z)
  have hsecond : w.2 = -(r⁻¹ • z.2) :=
    unitAnnulusGaugeModelEquiv_symm_snd A hsphere k r htranslation hr z
  have hsecondBound : ‖w.2‖ ≤ M * ‖z‖ := calc
    ‖w.2‖ = r⁻¹ * ‖z.2‖ := by
      rw [hsecond, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    _ ≤ rMin⁻¹ * ‖z.2‖ := mul_le_mul_of_nonneg_right (inv_anti₀ hMin hR) (norm_nonneg _)
    _ ≤ M * ‖z‖ := mul_le_mul (le_max_right C _) (norm_snd_le z) (norm_nonneg _) hM
  change ‖w‖ ≤ M * ‖z‖
  rw [Prod.norm_def]
  exact max_le hfirstBound hsecondBound

end Schauder.Analyticity
