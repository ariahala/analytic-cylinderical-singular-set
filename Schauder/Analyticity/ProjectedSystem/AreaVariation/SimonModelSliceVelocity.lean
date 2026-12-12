import Schauder.Analyticity.ProjectedSystem.DegreeOne.DegreeOneModelSliceVelocity
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonModelAngularIndex
import Schauder.Geometry.Link.Spectral.LinkTranslationKernel

/-! # The normal velocity of the joint Simon slice variation -/

namespace Schauder.Analyticity

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

open Set
open scoped ContDiff Topology

noncomputable section
variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}
  {U : Set ↥(linkDegreeOneSubspace A k)}

private theorem smoothSection_eq_of_jet {u w : SmoothNormalSection A}
    (he : (smoothLinkSobolev A hs 0 u).val = (smoothLinkSobolev A hs 0 w).val) : u = w := by
  let z : SmoothNormalSection A := ⟨fun θ => u.val θ - w.val θ, fun i m => (u.property i m).sub (w.property i m)⟩
  have hz := smoothLinkSobolev_linear_combination A hs 0 u w z 1 (-1) (fun θ => by simp [z,sub_eq_add_neg])
  have hz' : (smoothLinkSobolev A hs 0 z).val = 0 := by
    simpa only [one_smul,neg_one_smul,Submodule.coe_add,Submodule.coe_neg,he,add_neg_cancel] using congrArg Subtype.val hz
  apply Subtype.ext
  funext θ
  apply Subtype.ext
  exact sub_eq_zero.mp ((smoothLinkSobolev_zero_eq_zero_iff A hs z).mp hz' θ)

theorem HasSimonGaugeModelGeometry.modelDegreeOneVelocity_eq_section
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U)
    (hv : v 0 = 0) (b : linkDegreeOneSubspace A k) (θ : Γ) :
    modelDegreeOneVelocity v θ b = ((simonModelDegreeOneSection A hs b).val θ).val := by
  obtain ⟨w,_,hw,he⟩ := hg.exists_modelDegreeOneVelocity_eigenfield hU h₀ hv b
  rw [he, smoothSection_eq_of_jet (hw.trans (simonModelDegreeOneSection_jet A hs b).symm)]

/-- Joint first variation of the actual parametrization with simultaneous
translation, link label, and transported graph height. -/
theorem HasSimonGaugeModelGeometry.hasDerivAt_simonSlicePoint_model
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d))
    (p : Point n) (θ : Γ) :
    HasDerivAt (fun t : ℝ => simonSlicePoint v (fun x => t • H x) (fun x => (t • a x,t • b x)) p θ)
      (a p + p.1 • modelDegreeOneVelocity v θ (b p) + H p θ,0) 0 := by
  have hline {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E) :
      HasDerivAt (fun t : ℝ => t • e) e 0 := by
    simpa only [id_eq,one_smul] using (hasDerivAt_id (0:ℝ)).smul_const e
  have hD := (hg.contDiffAt_modelLinkDirection hU h₀ θ).differentiableAt (by simp)
  have hlabel := hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline (b p)) (zero_smul ℝ _).symm
  have hT : DifferentiableAt ℝ (fun c => linkPolarNormalTransportAt (v c) θ) 0 := by
    obtain ⟨_,_,_,_,_,ht,_⟩ := hg
    obtain ⟨i,hi⟩ := A.covers θ
    let x := (A.param i).symm θ
    have hx := (A.param i).map_target hi
    have he : A.param i x = θ := (A.param i).right_inv hi
    rw [← he]
    have hAt : ((0 : ↥(linkDegreeOneSubspace A k)), x) ∈ U ×ˢ (A.param i).source := ⟨h₀,hx⟩
    have hpair : ContDiffAt ℝ ∞ (fun a : ↥(linkDegreeOneSubspace A k) => (a,x)) 0 := contDiffAt_id.prodMk contDiffAt_const
    exact (((ht i).contDiffAt ((hU.prod (A.param i).open_source).mem_nhds hAt)).comp 0
      (f := fun a : ↥(linkDegreeOneSubspace A k) => (a,x)) hpair).differentiableAt (by simp)
  have ht := hT.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline (b p)) (zero_smul ℝ _).symm
  have hH := ht.clm_apply (hline (H p θ))
  have hall := (((hline (a p)).add (hlabel.const_smul p.1)).add hH).prodMk (hasDerivAt_const 0 p.2)
  simpa only [simonSlicePoint,Function.comp_def,ContinuousMap.smul_apply,zero_smul,hv,
    linkPolarNormalTransportAt_zero hs,one_apply_eq_self,Pi.add_apply,Pi.smul_apply,map_zero,add_zero,zero_add,
    modelDegreeOneVelocity] using hall

/-- The normal projection of the actual velocity agrees pointwise with
the representative whose full cone Jacobi index splits into the three modes. -/
theorem HasSimonGaugeModelGeometry.projected_deriv_simonSlicePoint_model
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d))
    (h : Point n → SmoothNormalSection A) (hH : ∀ p θ, H p θ = ((h p).val θ).val) (p : Point n) (θ : Γ) :
    (sphericalNormalFiber Γ θ).starProjection
      (deriv (fun t : ℝ => simonSlicePoint v (fun x => t • H x) (fun x => (t • a x,t • b x)) p θ) 0).1 =
        ((simonModelNormalSection A hs (a p) (b p) (h p) p.1).val θ).val := by
  rw [(hg.hasDerivAt_simonSlicePoint_model hU h₀ hv a b H p θ).deriv,
    hg.modelDegreeOneVelocity_eq_section hU h₀ hv, hH,map_add,map_add,map_smul]
  rw [Submodule.starProjection_eq_self_iff.mpr ((simonModelDegreeOneSection A hs (b p)).val θ).property,
    Submodule.starProjection_eq_self_iff.mpr ((h p).val θ).property]
  change _ = (sphericalNormalFiber Γ θ).starProjection (a p) +
    p.1 • ((simonModelDegreeOneSection A hs (b p)).val θ).val + (1 : ℝ) • ((h p).val θ).val
  rw [one_smul]

/-- The unprojected horizontal velocity of the joint parametrization. -/
def simonModelPhysicalVelocity (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ,Vec d)) (v : linkDegreeOneSubspace A k → NormalSection Γ)
    (p : Point n) (θ : Γ) : Vec d :=
  a p + p.1 • modelDegreeOneVelocity v θ (b p) + H p θ

end
end Schauder.Analyticity
