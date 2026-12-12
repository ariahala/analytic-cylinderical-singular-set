import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonSliceEmbeddingAngular
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonSliceEmbeddingBaseSlope
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonConeEmbedding

/-! # The regular physical Simon slice is an embedding of the punctured cylinder -/

namespace Schauder.Analyticity

open Metric Set

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

/-- The geometric parametrization in physical units on the punctured base
and the fixed link. The radial and axial components have the manuscript's order. -/
noncomputable def SimonPhysicalSlice.parametrization
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (z : SimonAnnularCenter n τ × Γ) : Vec d × Vec n := simonSlicePoint v P.height P.gauge z.1.val z.2

theorem SimonPhysicalSlice.range_parametrization_subset_regular
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q) :
    range P.parametrization ⊆ splitCoords d n '' regularSet (k+n) (weight M).support := by
  rintro x ⟨z,rfl⟩
  exact P.regular_image z.1 _ (mem_ball_self (div_pos z.1.property.1.1 (by norm_num))) z.2

/-- A common coefficient for the relative distortion of physical distances.
The base derivative and the angular chord term control all pairs, even at
different spine points or on different components of the fixed link. -/
noncomputable def simonSliceDistortionConstant (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (K C H : ℝ) (Cs : ℕ → ℝ) : ℝ :=
  let L := H+2*C
  let V := D.angularC2SobolevConstant hsphere * (Cs (l+1)+H)
  let W := D.angularC2SobolevConstant hsphere * (Cs (l+2)+Cs (l+1)+H)
  simonSliceBaseSlopeConstant K L V W + 2*(D.chordLipschitzConstant*(K*L+(1+2*K)*V))

omit [CompactSpace Γ] in
theorem simonSliceDistortionConstant_nonneg (D : AnnularChartCover A) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hH : 0 ≤ H) (hCs : ∀ s, 0 ≤ Cs s) :
    0 ≤ simonSliceDistortionConstant D hsphere K C H Cs := by
  unfold simonSliceDistortionConstant simonSliceBaseSlopeConstant
  have hD := D.angularC2SobolevConstant_nonneg hsphere
  have hD' := zero_le_one.trans D.one_le_chordLipschitzConstant
  positivity [hCs (l+1), hCs (l+2)]

set_option cleanup.letToHave false in
set_option maxHeartbeats 900000 in
/-- The actual surface parametrization has relative distance error O(ε) from
the undeformed cone times its spine, uniformly down to radius zero. -/
theorem SimonPhysicalSlice.slicePoint_distortion
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (D : AnnularChartCover A) {r K : ℝ} (hm : SimonSliceEmbeddingModelBounds D v r K)
    (hr₁ : r ≤ 1) (hK : 0 ≤ K) (hτ₁ : τ ≤ 1) (hσ : 0 ≤ σ) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hC : 0 ≤ C) (hCs : ∀ s, 0 ≤ Cs s) {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    {H : ℝ} (hH : 0 ≤ H) (hχ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ)
    (hf : FrozenSimonHolderEstimate A hsphere k (l+1) Φ q χ σ (H*ε))
    (hsmall : (H+2*C)*ε ≤ r) (z w : SimonAnnularCenter n τ × Γ) :
    |dist (P.parametrization z) (P.parametrization w) - dist (simonModelPoint z) (simonModelPoint w)| ≤
      (simonSliceDistortionConstant D hsphere K C H Cs*ε)*dist (simonModelPoint z) (simonModelPoint w) := by
  let L := H+2*C
  let V := D.angularC2SobolevConstant hsphere * (Cs (l+1)+H)
  let W := D.angularC2SobolevConstant hsphere * (Cs (l+2)+Cs (l+1)+H)
  let Lb := simonSliceBaseSlopeConstant K L V W
  let La := D.chordLipschitzConstant*(K*L+(1+2*K)*V)
  let S := Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ
  let E (p : Point n) (θ : Γ) := simonSliceTransverseError v P.height P.gauge θ p
  have hD := D.angularC2SobolevConstant_nonneg hsphere
  have hD' := zero_le_one.trans D.one_le_chordLipschitzConstant
  have hLb : 0 ≤ Lb*ε := by dsimp [Lb,L,V,W,simonSliceBaseSlopeConstant]; positivity [hCs (l+1),hCs (l+2)]
  have hLa : 0 ≤ La*ε := by dsimp [La,L,V]; positivity [hCs (l+1)]
  have hslope (θ : Γ) (p : Point n) (hp : p ∈ S) := P.baseDerivative_transverseError_le D hm
    hr₁ hK hτ₁ hσ hε hε₁ hC (hCs _) (hCs _) hH hχ hf hsmall ⟨p,hp⟩ θ
  have hbase (p) (hp : p ∈ S) (p') (hp' : p' ∈ S) (θ : Γ) :
      dist (E p θ) (E p' θ) ≤ (Lb*ε)*dist p p' := by
    rw [dist_eq_norm,dist_eq_norm]
    have hconv : Convex ℝ S := (convex_Ioo _ _).prod (convex_ball (0 : Vec n) τ)
    exact hconv.norm_image_sub_le_of_norm_fderiv_le (f := simonSliceTransverseError v P.height P.gauge θ)
      (fun x hx => (hslope θ x hx).1) (fun x hx => (hslope θ x hx).2) hp' hp
  have ha (p) (hp : p ∈ S) (θ φ : Γ) : dist (E p θ) (E p φ) ≤ (La*ε)*(p.1*dist θ φ) :=
    P.angular_transverseError_le D hm hr₁ hK hτ₁ hσ hε hC (hCs _) hH hχ hf hsmall ⟨p,hp⟩ θ φ
  have he (x : SimonAnnularCenter n τ × Γ) : perturbedSimonCone E x = P.parametrization x := by
    apply Prod.ext
    · change x.1.val.1 • x.2.val + ((simonSlicePoint v P.height P.gauge x.1.val x.2).1 - x.1.val.1 • x.2.val) = _
      exact add_sub_cancel _ _
    · simp [perturbedSimonCone,simonModelPoint,SimonPhysicalSlice.parametrization,simonSlicePoint]
  have h := perturbedSimonCone_distortion (S := S) hsphere (fun p hp => hp.1.1) E hLb hLa hbase ha z w
  rw [he z,he w] at h
  exact h.trans_eq (by change (Lb*ε+2*(La*ε))*_ = ((Lb+2*La)*ε)*_; ring)

end Schauder.Analyticity
