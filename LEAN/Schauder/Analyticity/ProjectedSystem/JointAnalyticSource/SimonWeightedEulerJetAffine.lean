import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonAreaCovectorTaylor

/-! # Covariant area jets and their radius-weighted Hessian contributions -/

namespace Schauder.Analyticity

open ContinuousLinearMap

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n d l : ℕ}

local notation "Z" => Point n × Vec l
local notation "J" => SimonAreaFirstJet E n d l
local notation "baseIn" => ContinuousLinearMap.inl ℝ (Point n) (Vec l)
local notation "angleIn" => ContinuousLinearMap.inr ℝ (Point n) (Vec l)
local notation "radialFst" => ContinuousLinearMap.fst ℝ ℝ (Vec n)

local instance simonAreaChartContinuousSMul : ContinuousSMul ℝ (Point n × Vec l) := by
  let _ : ContinuousSMul ℝ (Point n) := Prod.continuousSMul
  exact Prod.continuousSMul

/-- The chartwise second jets before inserting the radial factors: the
center and label Hessians and the joint base-angular Hessian of divided height. -/
abbrev SimonAreaChartSecondJet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n d l : ℕ) :=
  (Point n →L[ℝ] Point n →L[ℝ] Vec d) × (Point n →L[ℝ] Point n →L[ℝ] E) ×
    ((Point n × Vec l) →L[ℝ] (Point n × Vec l) →L[ℝ] Vec d)

local notation "S" => SimonAreaChartSecondJet E n d l

/-- The six covariant first jets realized by arbitrary center, label, and
divided-height fields. The fifth component is the base gradient of
`h = r • q` by the product rule. The last component uses the prescribed
angular normal projection. -/
def simonCovariantJetOfFields (a : Point n → Vec d) (b : Point n → E)
    (q : Z → Vec d) (N : Vec l → Vec d →L[ℝ] Vec d) (z : Z) : J :=
  let r := z.1.1
  let Dq := fderiv ℝ q z
  (b z.1, fderiv ℝ a z.1, r • fderiv ℝ b z.1, q z,
    r • Dq.comp baseIn + (radialFst).smulRight (q z), (N z.2).comp (Dq.comp angleIn))

/-- The chart formula agrees with the physical base derivative and the
covariant angular derivative in the definition of the area jet. -/
theorem simonCovariantJetOfFields_eq_base_angular
    (a : Point n → Vec d) (b : Point n → E) (q : Z → Vec d)
    (N : Vec l → Vec d →L[ℝ] Vec d) {p : Point n} {x : Vec l}
    (hq : DifferentiableAt ℝ q (p, x)) :
    simonCovariantJetOfFields a b q N (p, x) =
      (b p, fderiv ℝ a p, p.1 • fderiv ℝ b p, q (p, x),
        fderiv ℝ (fun y : Point n => y.1 • q (y, x)) p,
        (N x).comp (fderiv ℝ (fun y : Vec l => q (p, y)) x)) := by
  have hBase : HasFDerivAt (fun y : Point n => (y, x)) baseIn p := by
    simpa only [inl_apply, Prod.mk_add_mk, add_zero, zero_add] using
      (baseIn).hasFDerivAt.add_const ((0 : Point n), x)
  have hAngle : HasFDerivAt (fun y : Vec l => (p, y)) angleIn x := by
    simpa only [inr_apply, Prod.mk_add_mk, add_zero, zero_add] using
      (angleIn).hasFDerivAt.const_add (p, (0 : Vec l))
  have hHeight := (radialFst).hasFDerivAt.smul (hq.hasFDerivAt.comp p hBase)
  have hAngular := hq.hasFDerivAt.comp x hAngle
  change HasFDerivAt (fun y : Point n => y.1 • q (y, x)) _ p at hHeight
  change HasFDerivAt (fun y : Vec l => q (p, y)) _ x at hAngular
  rw [hHeight.fderiv, hAngular.fderiv]
  rfl

/-- The part of the same jet derivative that is linear in the three
Hessians. A base direction differentiated with weight `r` therefore has
the factors `r` on the center Hessian, `r²` on the label and base-height
Hessians, and `r` on the mixed base-angular height Hessian. -/
def simonCovariantJetDerivativeSecondPart (N : Vec d →L[ℝ] Vec d) (z ξ : Z) :
    S →ₗ[ℝ] J where
  toFun H :=
    (0, H.1 ξ.1, z.1.1 • H.2.1 ξ.1, 0,
      z.1.1 • (H.2.2 ξ).comp baseIn, N.comp ((H.2.2 ξ).comp angleIn))
  map_add' H K := by
    simp only [Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, add_apply, zero_add, smul_add,
      add_comp, comp_add]
  map_smul' c H := by
    obtain ⟨A, B, Q⟩ := H
    simp only [RingHom.id_apply, Prod.smul_mk, smul_apply,
      smul_zero, smul_comp, comp_smul, smul_comm z.1.1 c]

/-- In a radius-weighted base derivative the Hessians carry precisely the
weights from the normalized second jets. -/
theorem radial_smul_simonCovariantJetDerivativeSecondPart_base
    (N : Vec d →L[ℝ] Vec d) (z : Z) (ξ : Point n) (H : S) :
    let r := z.1.1
    r • simonCovariantJetDerivativeSecondPart N z (ξ, 0) H =
      (0, r • H.1 ξ, r ^ 2 • H.2.1 ξ, 0,
        r ^ 2 • (H.2.2 (ξ, 0)).comp baseIn, r • N.comp ((H.2.2 (ξ, 0)).comp angleIn)) := by
  intro r
  simp only [simonCovariantJetDerivativeSecondPart, LinearMap.coe_mk, AddHom.coe_mk,
    Prod.smul_mk, smul_zero, smul_smul, pow_two, r]

/-- An angular derivative has the mixed base-angular Hessian with one
factor of radius and the angular Hessian with its normal projection. -/
theorem simonCovariantJetDerivativeSecondPart_angular
    (N : Vec d →L[ℝ] Vec d) (z : Z) (ξ : Vec l) (H : S) :
    simonCovariantJetDerivativeSecondPart N z (0, ξ) H =
      (0, 0, 0, 0, z.1.1 • (H.2.2 (0, ξ)).comp baseIn, N.comp ((H.2.2 (0, ξ)).comp angleIn)) := by
  simp only [simonCovariantJetDerivativeSecondPart, LinearMap.coe_mk, AddHom.coe_mk,
    map_zero, smul_zero]

end

end Schauder.Analyticity
