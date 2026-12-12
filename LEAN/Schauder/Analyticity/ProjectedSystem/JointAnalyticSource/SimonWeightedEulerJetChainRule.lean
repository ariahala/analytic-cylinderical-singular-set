import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonWeightedEulerJetAffine

/-! # The chain rule for realized covariant area jets -/

namespace Schauder.Analyticity

open ContinuousLinearMap

noncomputable section

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n d l : ℕ}

local notation "Z" => Point n × Vec l
local notation "J" => SimonAreaFirstJet E n d l
local notation "S" => SimonAreaChartSecondJet E n d l
local notation "baseIn" => ContinuousLinearMap.inl ℝ (Point n) (Vec l)
local notation "angleIn" => ContinuousLinearMap.inr ℝ (Point n) (Vec l)
local notation "radialFst" => ContinuousLinearMap.fst ℝ ℝ (Vec n)
local notation "base" => ContinuousLinearMap.fst ℝ (Point n) (Vec l)
local notation "angle" => ContinuousLinearMap.snd ℝ (Point n) (Vec l)
local instance simonAreaJetChainContinuousSMul : ContinuousSMul ℝ (Point n × Vec l) := by
  let _ : ContinuousSMul ℝ (Point n) := Prod.continuousSMul
  exact Prod.continuousSMul

local instance simonCovariantFirstJetContinuousSMul : ContinuousSMul ℝ J := by
  let _ : IsBoundedSMul ℝ J := NormedSpace.toIsBoundedSMul
  exact IsBoundedSMul.continuousSMul

private theorem t2Space_of_metric (X : Type*) [MetricSpace X] : T2Space X := inferInstance

local instance simonCovariantFirstJetT2Space : T2Space J := t2Space_of_metric J

private def chartRadiusCLM (n l : ℕ) : (Point n × Vec l) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (Vec n)).comp (ContinuousLinearMap.fst ℝ (Point n) (Vec l))

/-- The derivative contributions involving only first jets of the fields and
the derivative of the angular normal projection. -/
def simonCovariantJetDerivativeFirstPart (b : Point n → E)
    (q : Z → Vec d) (N : Vec l → Vec d →L[ℝ] Vec d) (z ξ : Z) : J :=
  let Dq := fderiv ℝ q z
  (fderiv ℝ b z.1 ξ.1, 0, ξ.1.1 • fderiv ℝ b z.1, Dq ξ,
    ξ.1.1 • Dq.comp baseIn + (radialFst).smulRight (Dq ξ),
    (fderiv ℝ N z.2 ξ.2).comp (Dq.comp angleIn))

private def covariantJetFDeriv (z : Z) (Db : Point n →L[ℝ] E) (Dq : Z →L[ℝ] Vec d)
    (N : Vec d →L[ℝ] Vec d) (DN : Vec l →L[ℝ] Vec d →L[ℝ] Vec d)
    (H : S) : Z →L[ℝ] J :=
  let toBase := (compL ℝ (Point n) Z (Vec d)).flip baseIn
  let toAngle := (compL ℝ (Vec l) Z (Vec d)).flip angleIn
  let radialHeight := smulRightL ℝ (Point n) (Vec d) radialFst
  (Db.comp base).prod ((H.1.comp base).prod
    ((z.1.1 • H.2.1.comp base + (chartRadiusCLM n l).smulRight Db).prod (Dq.prod
      ((z.1.1 • toBase.comp H.2.2 + (chartRadiusCLM n l).smulRight (toBase Dq) +
          radialHeight.comp Dq).prod
        (((compL ℝ (Vec l) (Vec d) (Vec d)) N).comp (toAngle.comp H.2.2) +
          ((compL ℝ (Vec l) (Vec d) (Vec d)).flip (toAngle Dq)).comp (DN.comp angle))))))

private theorem hasFDerivAt_simonCovariantJetOfFields
    (a : Point n → Vec d) (b : Point n → E) (q : Z → Vec d)
    (N : Vec l → Vec d →L[ℝ] Vec d) {z : Z}
    (hb : DifferentiableAt ℝ b z.1) (hq : DifferentiableAt ℝ q z)
    (hN : DifferentiableAt ℝ N z.2)
    (ha₂ : DifferentiableAt ℝ (fderiv ℝ a) z.1)
    (hb₂ : DifferentiableAt ℝ (fderiv ℝ b) z.1)
    (hq₂ : DifferentiableAt ℝ (fderiv ℝ q) z) :
    HasFDerivAt (simonCovariantJetOfFields a b q N)
      (covariantJetFDeriv z (fderiv ℝ b z.1) (fderiv ℝ q z) (N z.2) (fderiv ℝ N z.2)
        (fderiv ℝ (fderiv ℝ a) z.1, fderiv ℝ (fderiv ℝ b) z.1, fderiv ℝ (fderiv ℝ q) z)) z := by
  let toBase := (compL ℝ (Point n) Z (Vec d)).flip baseIn
  let toAngle := (compL ℝ (Vec l) Z (Vec d)).flip angleIn
  let radialHeight := smulRightL ℝ (Point n) (Vec d) radialFst
  have hr : HasFDerivAt (fun w : Z => w.1.1) (chartRadiusCLM n l) z :=
    (chartRadiusCLM n l).hasFDerivAt
  have hb₀ := hb.hasFDerivAt.comp z (base).hasFDerivAt
  have ha₁ := ha₂.hasFDerivAt.comp z (base).hasFDerivAt
  have hb₁ := hr.smul (hb₂.hasFDerivAt.comp z (base).hasFDerivAt)
  have hqb := toBase.hasFDerivAt.comp z hq₂.hasFDerivAt
  have hqa := toAngle.hasFDerivAt.comp z hq₂.hasFDerivAt
  have hh := (hr.smul hqb).add (radialHeight.hasFDerivAt.comp z hq.hasFDerivAt)
  have hn := (hN.hasFDerivAt.comp z (angle).hasFDerivAt).clm_comp hqa
  exact hb₀.prodMk (ha₁.prodMk (hb₁.prodMk (hq.hasFDerivAt.prodMk (hh.prodMk hn))))

private theorem covariantJetFDeriv_apply (z ξ : Z) (Db : Point n →L[ℝ] E) (Dq : Z →L[ℝ] Vec d)
    (N : Vec d →L[ℝ] Vec d) (DN : Vec l →L[ℝ] Vec d →L[ℝ] Vec d) (H : S) :
    covariantJetFDeriv z Db Dq N DN H ξ =
      (Db ξ.1, H.1 ξ.1, z.1.1 • H.2.1 ξ.1 + ξ.1.1 • Db, Dq ξ,
        z.1.1 • (H.2.2 ξ).comp baseIn + ξ.1.1 • Dq.comp baseIn + (radialFst).smulRight (Dq ξ),
        N.comp ((H.2.2 ξ).comp angleIn) + (DN ξ.2).comp (Dq.comp angleIn)) := by
  simp only [covariantJetFDeriv, chartRadiusCLM, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply, smul_apply,
    smulRight_apply, flip_apply, compL_apply]
  rfl

/-- The derivative of the physical first jet splits into the first-order
terms and the linear action on the three Hessians. -/
theorem fderiv_simonCovariantJetOfFields_apply
    (a : Point n → Vec d) (b : Point n → E) (q : Z → Vec d)
    (N : Vec l → Vec d →L[ℝ] Vec d) {z : Z}
    (hb : DifferentiableAt ℝ b z.1) (hq : DifferentiableAt ℝ q z)
    (hN : DifferentiableAt ℝ N z.2)
    (ha₂ : DifferentiableAt ℝ (fderiv ℝ a) z.1)
    (hb₂ : DifferentiableAt ℝ (fderiv ℝ b) z.1)
    (hq₂ : DifferentiableAt ℝ (fderiv ℝ q) z) (ξ : Z) :
    fderiv ℝ (simonCovariantJetOfFields a b q N) z ξ =
      simonCovariantJetDerivativeFirstPart b q N z ξ +
        simonCovariantJetDerivativeSecondPart (N z.2) z ξ
          (fderiv ℝ (fderiv ℝ a) z.1, fderiv ℝ (fderiv ℝ b) z.1, fderiv ℝ (fderiv ℝ q) z) := by
  rw [(hasFDerivAt_simonCovariantJetOfFields a b q N hb hq hN ha₂ hb₂ hq₂).fderiv,
    covariantJetFDeriv_apply]
  simp only [simonCovariantJetDerivativeFirstPart, simonCovariantJetDerivativeSecondPart,
    LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_add_mk, add_zero, zero_add]
  simp only [Prod.mk.injEq, true_and]
  exact ⟨add_comm _ _, (add_assoc _ _ _).trans (add_comm _ _), add_comm _ _⟩

/-- Composing a chart flux with the realized jet leaves its differentiated
Hessian term linear. Derivatives of the angular chart coordinate enter only
the first-order term. -/
theorem fderiv_comp_simonCovariantJetOfFields_apply
    (F : Vec l × J → Y) (a : Point n → Vec d) (b : Point n → E)
    (q : Z → Vec d) (N : Vec l → Vec d →L[ℝ] Vec d) {z : Z}
    (hF : DifferentiableAt ℝ F (z.2, simonCovariantJetOfFields a b q N z))
    (hb : DifferentiableAt ℝ b z.1) (hq : DifferentiableAt ℝ q z)
    (hN : DifferentiableAt ℝ N z.2)
    (ha₂ : DifferentiableAt ℝ (fderiv ℝ a) z.1)
    (hb₂ : DifferentiableAt ℝ (fderiv ℝ b) z.1)
    (hq₂ : DifferentiableAt ℝ (fderiv ℝ q) z) (ξ : Z) :
    let L := fderiv ℝ F (z.2, simonCovariantJetOfFields a b q N z)
    let LH := ((L.comp (ContinuousLinearMap.inr ℝ (Vec l) J)).toLinearMap).comp
      (simonCovariantJetDerivativeSecondPart (N z.2) z ξ)
    fderiv ℝ (fun w => F (w.2, simonCovariantJetOfFields a b q N w)) z ξ =
      L (ξ.2, simonCovariantJetDerivativeFirstPart b q N z ξ) +
        LH (fderiv ℝ (fderiv ℝ a) z.1, fderiv ℝ (fderiv ℝ b) z.1, fderiv ℝ (fderiv ℝ q) z) := by
  intro L LH
  let jet := simonCovariantJetOfFields a b q N
  have hj : DifferentiableAt ℝ jet z :=
    (hasFDerivAt_simonCovariantJetOfFields a b q N hb hq hN ha₂ hb₂ hq₂).differentiableAt
  have hp : HasFDerivAt (fun w : Z => (w.2, jet w))
      ((angle).prod (fderiv ℝ jet z)) z :=
    (angle).hasFDerivAt.prodMk hj.hasFDerivAt
  have hf : HasFDerivAt (fun w : Z => F (w.2, jet w))
      (L.comp ((angle).prod (fderiv ℝ jet z))) z := hF.hasFDerivAt.comp z hp
  change fderiv ℝ (fun w => F (w.2, jet w)) z ξ = _
  rw [hf.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
  have hjξ := fderiv_simonCovariantJetOfFields_apply a b q N hb hq hN ha₂ hb₂ hq₂ ξ
  change fderiv ℝ jet z ξ = _ at hjξ
  rw [hjξ]
  let first := simonCovariantJetDerivativeFirstPart b q N z ξ
  let second := simonCovariantJetDerivativeSecondPart (N z.2) z ξ
    (fderiv ℝ (fderiv ℝ a) z.1, fderiv ℝ (fderiv ℝ b) z.1, fderiv ℝ (fderiv ℝ q) z)
  change L (ξ.2, first + second) = L (ξ.2, first) + L (0, second)
  have hpair : (ξ.2, first + second) = (ξ.2, first) + (0, second) := by
    change (ξ.2, first + second) = (ξ.2 + 0, first + second)
    rw [add_zero]
  exact (congrArg L hpair).trans (map_add L _ _)

/-- In a radius-weighted base derivative, the lower-order part is a function
of the six area jet slots. The weighted base gradient of divided height is
recovered from the base height slot by the product rule. -/
def simonCovariantJetWeightedBaseFirstPart (j : J) (ξ : Point n) : J :=
  let rDb := j.2.2.1
  let rDq := j.2.2.2.2.1 - (radialFst).smulRight j.2.2.2.1
  (rDb ξ, 0, ξ.1 • rDb, rDq ξ,
    ξ.1 • rDq + (radialFst).smulRight (rDq ξ), 0)

theorem radial_smul_simonCovariantJetDerivativeFirstPart_base
    (a : Point n → Vec d) (b : Point n → E) (q : Z → Vec d)
    (N : Vec l → Vec d →L[ℝ] Vec d) (z : Z) (ξ : Point n) :
    z.1.1 • simonCovariantJetDerivativeFirstPart b q N z (ξ, 0) =
      simonCovariantJetWeightedBaseFirstPart (simonCovariantJetOfFields a b q N z) ξ := by
  have hrank (u : Vec d) : z.1.1 • (radialFst).smulRight u =
      (radialFst).smulRight (z.1.1 • u) :=
    (map_smul (smulRightL ℝ (Point n) (Vec d) radialFst) z.1.1 u).symm
  have hBaseZero : z.1.1 • (0 : Point n →L[ℝ] Vec d) = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    simp only [smul_apply, zero_apply, smul_zero]
  have hAngularZero : z.1.1 • (0 : Vec l →L[ℝ] Vec d) = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    simp only [smul_apply, zero_apply, smul_zero]
  simp only [simonCovariantJetDerivativeFirstPart, simonCovariantJetWeightedBaseFirstPart,
    simonCovariantJetOfFields, add_sub_cancel_right, Prod.smul_mk, smul_apply,
    map_zero, zero_comp, smul_add, smul_comm z.1.1 ξ.1, hrank]
  rw [hBaseZero, hAngularZero]
  simp only [ContinuousLinearMap.comp_apply, inl_apply]

end

end Schauder.Analyticity
