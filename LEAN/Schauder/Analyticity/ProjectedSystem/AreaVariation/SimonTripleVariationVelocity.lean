import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonTripleVariation

/-! # First derivative of the three-component physical variation -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

private theorem hasDerivAt_affineLine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a u : E) :
    HasDerivAt (fun t : ℝ => a+t • u) u 0 := by
  simpa only [one_smul,id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add a

/-- Differentiate the three-field parametrization along an affine variation.
The initial height and gauge can be any physical fields in the model family. -/
theorem hasDerivAt_simonSlicePoint_affine
    (V δh : Point n → C(Γ,Vec d))
    (G δg : Point n → Vec d × ↥(linkDegreeOneSubspace A k))
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v)
    (p : Point n) (hp : (G p).2 ∈ U) (θ : Γ) :
    let b₀ := (G p).2
    let u := (δg p).2
    let Θ := fun b => linkDirection (v b) θ
    let L := fun b => linkPolarNormalTransportAt (v b) θ
    HasDerivAt (fun t : ℝ => (splitCoords d n).symm
      (simonSlicePoint v (fun a => V a + t • δh a) (fun a => G a + t • δg a) p θ))
      ((splitCoords d n).symm ((δg p).1 + p.1 • fderiv ℝ Θ b₀ u +
        (fderiv ℝ L b₀ u (V p θ) + L b₀ (δh p θ)),0)) 0 := by
  intro b₀ u Θ L
  obtain ⟨_,_,_,hg⟩ := hmodel
  obtain ⟨i,hi⟩ := A.covers θ
  let x := (A.param i).symm θ
  have hx := (A.param i).map_target hi
  have hθ : A.param i x = θ := (A.param i).right_inv hi
  have hAt : (b₀,x) ∈ U ×ˢ (A.param i).source := ⟨hp,hx⟩
  have hpair : ContDiffAt ℝ ∞ (fun b : ↥(linkDegreeOneSubspace A k) => (b,x)) b₀ :=
    contDiffAt_id.prodMk contDiffAt_const
  have hΘ : ContDiffAt ℝ ∞ Θ b₀ := by
    change ContDiffAt ℝ ∞ (fun b => linkDirection (v b) θ) b₀
    rw [← hθ]
    exact ((hg.2.1 i).contDiffAt ((hU.prod (A.param i).open_source).mem_nhds hAt)).comp b₀
      (f := fun b => (b,x)) hpair
  have hL : ContDiffAt ℝ ∞ L b₀ := by
    change ContDiffAt ℝ ∞ (fun b => linkPolarNormalTransportAt (v b) θ) b₀
    rw [← hθ]
    exact ((hg.2.2.1 i).contDiffAt ((hU.prod (A.param i).open_source).mem_nhds hAt)).comp b₀
      (f := fun b => (b,x)) hpair
  have hΘ' : HasDerivAt (fun t : ℝ => Θ (b₀+t • u)) (fderiv ℝ Θ b₀ u) 0 := by
    apply HasFDerivAt.comp_hasDerivAt (l := Θ) (f := fun t : ℝ => b₀+t • u)
    · simpa using (hΘ.differentiableAt (by simp)).hasFDerivAt
    · exact hasDerivAt_affineLine _ _
  have hL' : HasDerivAt (fun t : ℝ => L (b₀+t • u)) (fderiv ℝ L b₀ u) 0 := by
    apply HasFDerivAt.comp_hasDerivAt (l := L) (f := fun t : ℝ => b₀+t • u)
    · simpa using (hL.differentiableAt (by simp)).hasFDerivAt
    · exact hasDerivAt_affineLine _ _
  have htr := hL'.clm_apply (hasDerivAt_affineLine (V p θ) (δh p θ))
  simp only [zero_smul,add_zero] at htr
  have htrans := ((hasDerivAt_affineLine (G p).1 (δg p).1).add (hΘ'.const_smul p.1)).add htr
  exact (splitCoords d n).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (htrans.prodMk (hasDerivAt_const _ p.2))

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

/-- The transverse velocity consists of the translation, the derivative of the
link direction, and the two product-rule terms from the transported height. -/
noncomputable def tripleVariationVelocity (δh : Point n → C(Γ,Vec d))
    (δg : Point n → Vec d × ↥(linkDegreeOneSubspace A k)) (p : Point n) (θ : Γ) : Vec (d+n) :=
  let b₀ := (P.gauge p).2
  let B := (δg p).2
  let Θ := fun b => linkDirection (v b) θ
  let L := fun b => linkPolarNormalTransportAt (v b) θ
  (splitCoords d n).symm
    ((δg p).1 + p.1 • fderiv ℝ Θ b₀ B + (fderiv ℝ L b₀ B (P.height p θ) + L b₀ (δh p θ)),0)

/-- Differentiating the geometric path in the three prescribed source
directions gives the physical velocity, without a base or angular derivative
of the variations. -/
theorem hasDerivAt_tripleVariationPath (δh : Point n → C(Γ,Vec d))
    (δg : Point n → Vec d × ↥(linkDegreeOneSubspace A k))
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v)
    (p : Point n) (hp : (P.gauge p).2 ∈ U) (θ : Γ) :
    HasDerivAt (fun t : ℝ => P.tripleVariationPath δh δg t p θ)
      (P.tripleVariationVelocity δh δg p θ) 0 :=
  hasDerivAt_simonSlicePoint_affine P.height δh P.gauge δg hU hmodel p hp θ

end SimonPhysicalSlice

end Schauder.Analyticity
