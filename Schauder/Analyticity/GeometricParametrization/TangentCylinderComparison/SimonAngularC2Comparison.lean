import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkAngularC2Sobolev
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialPhysicalTrace

/-! # Angular C² comparison of a physical slice with its frozen cylinder -/

namespace Schauder.Analyticity

open Set Metric
open scoped ENNReal ContDiff

open private norm_finZero_tensor_apply_le norm_le_of_physicalAnnularHolderNorm_le_at
  from Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialPhysicalTrace

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}

/-- The order-zero residual Sobolev tensor supplies an actual smooth section
of the fixed normal bundle, with norm controlled at each point in the annulus. -/
theorem PhysicalAnnularAngularSobolevBound.exists_smooth_residual
    {s : ℕ} {Q : Point n → C(Γ,Vec d)} {φ : C(Γ,Vec d)} {c : Point n} {K : ℝ}
    (h : PhysicalAnnularAngularSobolevBound A hsphere s Q φ c.2 c.1 K)
    (hK : 0 ≤ K) {p : Point n} (hp : p ∈ physicalAnnularBaseBall c) :
    ∃ u : SmoothNormalSection A, (∀ θ, (u.val θ).val = Q p θ - φ θ) ∧
      ‖smoothLinkSobolev A hsphere (s+2) u‖ ≤ K := by
  obtain ⟨T,hrep,hb⟩ := h 0 (Nat.zero_le 2)
  obtain ⟨u,hu,hT⟩ := hrep p hp 0
  have he := norm_finZero_tensor_apply_le (T p) 0
  rw [hT] at he
  exact ⟨u,fun θ => (hu θ).trans (weightedAngularHeightJet_zero ..),he.trans
    (norm_le_of_physicalAnnularHolderNorm_le_at hK (hb 0 le_rfl zero_le_one).1 hp)⟩

/-- Adding the smooth frozen normal to the order-zero residual recovers the
actual divided height, pointwise on the whole fixed link. -/
theorem PhysicalAnnularAngularSobolevBound.exists_smooth_dividedHeight
    {s : ℕ} {Q : Point n → C(Γ,Vec d)} {φ : C(Γ,Vec d)} {c : Point n} {K : ℝ}
    (h : PhysicalAnnularAngularSobolevBound A hsphere s Q φ c.2 c.1 K)
    (hK : 0 ≤ K) {p : Point n} (hp : p ∈ physicalAnnularBaseBall c)
    (χ : SmoothNormalSection A) (hχ : ∀ θ, (χ.val θ).val = φ θ) :
    ∃ z : SmoothNormalSection A, (∀ θ, (z.val θ).val = Q p θ) ∧
      ‖smoothLinkSobolev A hsphere (s+2) z‖ ≤ K + ‖smoothLinkSobolev A hsphere (s+2) χ‖ := by
  obtain ⟨u,hu,hb⟩ := h.exists_smooth_residual hK hp
  let z : SmoothNormalSection A := ⟨u.val + χ.val,fun i j => (u.property i j).add (χ.property i j)⟩
  refine ⟨z,fun θ => ?_,?_⟩
  · change (u.val θ).val + (χ.val θ).val = Q p θ
    rw [hu θ,hχ θ,sub_add_cancel]
  · have he := smoothLinkSobolev_linear_combination A hsphere (s+2) u χ z 1 1
      (fun _ => by simp only [one_smul]; rfl)
    simp only [one_smul] at he
    rw [he]
    exact (norm_add_le (smoothLinkSobolev A hsphere (s+2) u) (smoothLinkSobolev A hsphere (s+2) χ)).trans
      (add_le_add hb le_rfl)

variable [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d}
  {b : Vec n → chart.domain} {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}
  {bounds : ℕ → ℝ → ℝ} {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
  {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

/-- The actual divided physical height differs from its frozen normal field by
`O(ε r^σ)` in the fixed-link C² norm, throughout the physical comparison ball
of radius `r / 8`. -/
theorem SimonPhysicalSlice.angularC2_comparison
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (D : AnnularChartCover A) (hCs : 0 ≤ Cs (l+1)) (hε : 0 ≤ ε)
    (c : SimonAnnularCenter n τ) {p : Point n} (hp : p ∈ physicalAnnularBaseBall c.val) :
    D.angularC2Norm (fun θ => P.dividedHeight p θ - (q c.spine).normal θ) ≤
      ENNReal.ofReal ((D.angularC2SobolevConstant hsphere * Cs (l+1)) * (ε*c.val.1^σ)) := by
  have hM := mul_nonneg (mul_nonneg hCs hε) (Real.rpow_nonneg c.property.1.1.le σ)
  obtain ⟨u,hu,hub⟩ := (P.angular_estimate c (l+1)).exists_smooth_residual hM hp
  have he : (fun θ => P.dividedHeight p θ-(q c.spine).normal θ) = fun θ => (u.val θ).val :=
    funext fun θ => (hu θ).symm
  rw [he]
  refine (D.angularC2Norm_le_sobolev hsphere u).trans (ENNReal.ofReal_le_ofReal ?_)
  exact (mul_le_mul_of_nonneg_left hub (D.angularC2SobolevConstant_nonneg hsphere)).trans_eq (by ring)

omit [CompactSpace Γ] in
/-- The frozen tangent section has angular C² norm bounded by the same
embedding constant times its inhomogeneous Simon profile bound. -/
theorem FrozenSimonHolderEstimate.angularC2_frozen
    {χ : ball (0 : Vec n) τ → SmoothNormalSection A} {H : ℝ}
    (hf : FrozenSimonHolderEstimate A hsphere k (l+1) Φ q χ σ (H*ε))
    (D : AnnularChartCover A) (hχ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ)
    (y : ball (0 : Vec n) τ) :
    D.angularC2Norm (q y).normal ≤ ENNReal.ofReal ((D.angularC2SobolevConstant hsphere * H) * ε) := by
  rw [show (⇑(q y).normal) = fun θ => ((χ y).val θ).val from funext (fun θ => (hχ y θ).symm)]
  have h := hf.1 y
  have hχb : ‖smoothLinkSobolev A hsphere (l+3) (χ y)‖ ≤ H*ε := by
    linarith only [h,norm_nonneg (q y).center,norm_nonneg (fderiv ℝ Φ y.val),norm_nonneg (q y).label]
  exact (D.angularC2Norm_le_sobolev hsphere (χ y)).trans (ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_left hχb (D.angularC2SobolevConstant_nonneg hsphere)).trans_eq
      (mul_assoc _ _ _).symm))

/-- Uniform angular C² smallness of the same divided physical height on positive
radii up to one. Both components of its decomposition are smooth normal sections. -/
theorem SimonPhysicalSlice.angularC2_smallness
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (D : AnnularChartCover A) (hCs : 0 ≤ Cs (l+1)) (hε : 0 ≤ ε) (hσ : 0 ≤ σ)
    {χ : ball (0 : Vec n) τ → SmoothNormalSection A} {H : ℝ}
    (hf : FrozenSimonHolderEstimate A hsphere k (l+1) Φ q χ σ (H*ε))
    (hχ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ)
    (c : SimonAnnularCenter n τ) (hr : c.val.1 ≤ 1) {p : Point n} (hp : p ∈ physicalAnnularBaseBall c.val) :
    D.angularC2Norm (P.dividedHeight p) ≤
      ENNReal.ofReal ((D.angularC2SobolevConstant hsphere * (Cs (l+1)+H))*ε) := by
  have hM := mul_nonneg (mul_nonneg hCs hε) (Real.rpow_nonneg c.property.1.1.le σ)
  obtain ⟨z,hz,hzb⟩ := (P.angular_estimate c (l+1)).exists_smooth_dividedHeight hM hp
    (χ c.spine) (hχ c.spine)
  have hw : ‖smoothLinkSobolev A hsphere (l+3) (χ c.spine)‖ ≤ H*ε := by
    have h := hf.1 c.spine
    linarith only [h,norm_nonneg (q c.spine).center,norm_nonneg (fderiv ℝ Φ c.spine.val),norm_nonneg (q c.spine).label]
  have huB := mul_le_of_le_one_right (mul_nonneg hCs hε) (Real.rpow_le_one c.property.1.1.le hr hσ)
  rw [show (⇑(P.dividedHeight p)) = fun θ => (z.val θ).val from funext (fun θ => (hz θ).symm)]
  exact (D.angularC2Norm_le_sobolev hsphere z).trans (ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_left (hzb.trans (add_le_add huB hw)) (D.angularC2SobolevConstant_nonneg hsphere)).trans_eq
      (by ring)))

/-- Pointwise physical height control, with the radial factor restored. -/
theorem SimonPhysicalSlice.norm_height_le_of_angularC2_smallness
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (D : AnnularChartCover A) (hCs : 0 ≤ Cs (l+1)) (hε : 0 ≤ ε) (hσ : 0 ≤ σ)
    {χ : ball (0 : Vec n) τ → SmoothNormalSection A} {H : ℝ} (hH : 0 ≤ H)
    (hf : FrozenSimonHolderEstimate A hsphere k (l+1) Φ q χ σ (H*ε))
    (hχ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ)
    (c : SimonAnnularCenter n τ) (hr : c.val.1 ≤ 1) (θ : Γ) :
    ‖P.height c.val θ‖ ≤ ((D.angularC2SobolevConstant hsphere * (Cs (l+1)+H))*ε)*c.val.1 := by
  have hB := mul_nonneg (mul_nonneg (D.angularC2SobolevConstant_nonneg hsphere) (add_nonneg hCs hH)) hε
  have hp : c.val ∈ physicalAnnularBaseBall c.val := mem_ball_self (div_pos c.property.1.1 (by norm_num))
  have h := (ENNReal.ofReal_le_ofReal_iff hB).mp ((D.norm_apply_le_angularC2Norm (P.dividedHeight c.val) θ).trans
    (P.angularC2_smallness D hCs hε hσ hf hχ c hr hp))
  have he : c.val.1 • P.dividedHeight c.val θ = P.height c.val θ :=
    smul_inv_smul₀ c.property.1.1.ne' _
  rw [← he,norm_smul,Real.norm_of_nonneg c.property.1.1.le,mul_comm c.val.1]
  exact mul_le_mul_of_nonneg_right h c.property.1.1.le

end Schauder.Analyticity
