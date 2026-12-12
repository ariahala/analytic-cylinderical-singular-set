import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonSliceRegularImage

/-! # First derivatives of the Simon slice parametrization -/

namespace Schauder.Analyticity

open Set
open scoped ContDiff

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The base tangent in the scaled jet variables. Here `a` is the center
derivative, `t` is the radius times the label derivative, `q` is height divided
by radius, and `w` is the undivided height derivative. -/
def simonSliceBaseTangent (v : E → NormalSection Γ) (θ : Γ) (β : E)
    (a : Vec d) (t : E) (q w : Vec d) (u : Point n) : Vec d × Vec n :=
  (a + u.1 • linkDirection (v β) θ +
    fderiv ℝ (fun b => linkDirection (v b) θ) β t +
    (fderiv ℝ (fun b => linkPolarNormalTransportAt (v b) θ) β t) q +
    linkPolarNormalTransportAt (v β) θ w, u.2)

/-- The radius-normalized angular tangent, with the label held fixed in the
angular derivatives. Here `q` and `w` are the divided height and its angular
derivative. -/
def simonSliceAngularTangent (A : LinkAtlas l Γ) (v : E → NormalSection Γ)
    (i : Fin A.count) (x : Vec l) (β : E) (q w : Vec d) (ξ : Vec l) : Vec d × Vec n :=
  (fderiv ℝ (fun z => linkDirection (v β) (A.param i z)) x ξ +
    (fderiv ℝ (fun z => linkPolarNormalTransportAt (v β) (A.param i z)) x ξ) q +
    linkPolarNormalTransportAt (v β) (A.param i x) w, 0)

set_option synthInstance.maxHeartbeats 100000 in
/-- The exact base derivative of the actual slice. The same formula gives
the radial column at `u = (1,0)` and axial columns at `u = (0,w)`. -/
theorem fderiv_simonSlicePoint_base_apply (v : E → NormalSection Γ)
    (V : Point n → C(Γ,Vec d)) (G : Point n → Vec d × E)
    {p : Point n} (hp : p.1 ≠ 0) (θ : Γ)
    (hG : DifferentiableAt ℝ G p)
    (hV : DifferentiableAt ℝ (fun z => V z θ) p)
    (hdir : DifferentiableAt ℝ (fun b => linkDirection (v b) θ) (G p).2)
    (htransport : DifferentiableAt ℝ (fun b => linkPolarNormalTransportAt (v b) θ) (G p).2)
    (u : Point n) :
    fderiv ℝ (fun z => simonSlicePoint v V G z θ) p u =
      simonSliceBaseTangent v θ (G p).2 (fderiv ℝ (fun z => (G z).1) p u)
        (p.1 • fderiv ℝ (fun z => (G z).2) p u) (p.1⁻¹ • V p θ)
        (fderiv ℝ (fun z => V z θ) p u) u := by
  have hlabel := hG.snd.hasFDerivAt
  have hΘ := hdir.hasFDerivAt.comp p hlabel
  have hP := htransport.hasFDerivAt.comp p hlabel
  have h := ((hG.fst.hasFDerivAt.add
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).smul hΘ)).add
    (hP.clm_apply hV.hasFDerivAt)).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  rw [show fderiv ℝ (fun z => simonSlicePoint v V G z θ) p = _ from h.fderiv]
  simp only [simonSliceBaseTangent, ContinuousLinearMap.prod_apply, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_fst',
    Function.comp_apply, map_smul, smul_smul, inv_mul_cancel₀ hp, one_smul]
  congr 1
  abel

set_option synthInstance.maxHeartbeats 100000 in
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The exact radius-normalized angular derivative of the actual slice. -/
theorem inv_smul_fderiv_simonSlicePoint_angular_apply (A : LinkAtlas l Γ)
    (v : E → NormalSection Γ) (V : Point n → C(Γ,Vec d)) (G : Point n → Vec d × E)
    (i : Fin A.count) {p : Point n} (hp : p.1 ≠ 0) {x : Vec l}
    (hV : DifferentiableAt ℝ (fun z => V p (A.param i z)) x)
    (hdir : DifferentiableAt ℝ (fun z => linkDirection (v (G p).2) (A.param i z)) x)
    (htransport : DifferentiableAt ℝ (fun z =>
      linkPolarNormalTransportAt (v (G p).2) (A.param i z)) x) (ξ : Vec l) :
    p.1⁻¹ • fderiv ℝ (fun z => simonSlicePoint v V G p (A.param i z)) x ξ =
      simonSliceAngularTangent A v i x (G p).2
        (p.1⁻¹ • V p (A.param i x)) (p.1⁻¹ • fderiv ℝ (fun z => V p (A.param i z)) x ξ) ξ := by
  have h := ((hdir.hasFDerivAt.const_smul p.1).const_add (G p).1).add
    (htransport.hasFDerivAt.clm_apply hV.hasFDerivAt)
  have hh := h.prodMk (hasFDerivAt_const x (c := p.2))
  rw [show fderiv ℝ (fun z => simonSlicePoint v V G p (A.param i z)) x = _ from hh.fderiv]
  simp only [simonSliceAngularTangent, ContinuousLinearMap.prod_apply, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, Prod.smul_mk, smul_zero, smul_add, map_smul, smul_smul,
    inv_mul_cancel₀ hp, one_smul]
  congr 1
  abel

end

end Schauder.Analyticity
