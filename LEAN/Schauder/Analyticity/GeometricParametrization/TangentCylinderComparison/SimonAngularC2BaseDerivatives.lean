import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonAngularC2Comparison

/-! # The first physical base derivatives of the height -/

namespace Schauder.Analyticity

open Filter Set Metric
open scoped ContDiff ENNReal Topology

open private norm_le_of_physicalAnnularHolderNorm_le_at from Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialPhysicalTrace

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}

/-- Every base direction of the weighted first derivative is an actual smooth
normal section of the fixed link. Its Sobolev bound scales by the operator norm
of the direction. -/
theorem PhysicalAnnularAngularSobolevBound.exists_smooth_weighted_firstDerivative
    {s : ℕ} {Q : Point n → C(Γ,Vec d)} {φ : C(Γ,Vec d)} {c : Point n} {K : ℝ}
    (h : PhysicalAnnularAngularSobolevBound A hsphere s Q φ c.2 c.1 K)
    (hK : 0 ≤ K) {p : Point n} (hp : p ∈ physicalAnnularBaseBall c)
    (hQ : ∀ θ : Γ, ContDiffAt ℝ 1 (fun x => Q x θ) p) (w : Point n) :
    ∃ u : SmoothNormalSection A, (∀ θ, (u.val θ).val = p.1 • fderiv ℝ (fun x => Q x θ) p w) ∧
      ‖smoothLinkSobolev A hsphere (s+1) u‖ ≤ K*‖w‖ := by
  obtain ⟨T,hrep,hb⟩ := h 1 (by decide)
  let e (_ : Fin 1) := w
  obtain ⟨u,hu,hT⟩ := hrep p hp e
  have hTnorm := norm_le_of_physicalAnnularHolderNorm_le_at hK (hb 0 le_rfl zero_le_one).1 hp
  refine ⟨u,?_,?_⟩
  · intro θ
    rw [hu θ,weightedAngularHeightJet_succ Q φ 0 p θ (hQ θ)]
    change (p.1 : ℝ)^1 • iteratedFDeriv ℝ 1 (fun x => Q x θ) p e = _
    rw [pow_one,iteratedFDeriv_one_apply]
  · have he : ‖T p e‖ ≤ ‖T p‖*‖w‖ := by simpa only [Fin.prod_univ_one, e] using (T p).le_opNorm e
    rw [hT] at he
    exact he.trans (mul_le_mul_of_nonneg_right hTnorm (norm_nonneg _))

variable [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d}
  {b : Vec n → chart.domain} {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}
  {bounds : ℕ → ℝ → ℝ} {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
  {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

/-- The entire angular C² norm of a weighted first base derivative decays at
the Simon rate, for every radial and axial direction at once. -/
theorem SimonPhysicalSlice.angularC2_weighted_firstDerivative
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (D : AnnularChartCover A) (hCs : 0 ≤ Cs (l+2)) (hε : 0 ≤ ε)
    (c : SimonAnnularCenter n τ) {p : Point n} (hp : p ∈ physicalAnnularBaseBall c.val)
    (w : Point n) :
    D.angularC2Norm (fun θ => p.1 • fderiv ℝ (fun x => P.dividedHeight x θ) p w) ≤
      ENNReal.ofReal (((D.angularC2SobolevConstant hsphere * Cs (l+2)) * (ε*c.val.1^σ))*‖w‖) := by
  have hM := mul_nonneg (mul_nonneg hCs hε) (Real.rpow_nonneg c.property.1.1.le σ)
  have hs (θ : Γ) : ContDiffAt ℝ 1 (fun x => P.dividedHeight x θ) p :=
    (ContinuousMap.evalCLM ℝ θ : C(Γ,Vec d) →L[ℝ] Vec d).contDiff.contDiffAt.comp p
      (((P.dividedHeight_smooth_on_ball c).contDiffAt (isOpen_ball.mem_nhds hp)).of_le (by simp))
  obtain ⟨u,hu,hub⟩ := (P.angular_estimate c (l+2)).exists_smooth_weighted_firstDerivative hM hp hs w
  rw [show (fun θ => p.1 • fderiv ℝ (fun x => P.dividedHeight x θ) p w) = fun θ => (u.val θ).val
    from funext (fun θ => (hu θ).symm)]
  exact (D.angularC2Norm_le_sobolev hsphere u).trans (ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_left hub (D.angularC2SobolevConstant_nonneg hsphere)).trans_eq (by ring)))

/-- The actual divided height is a smooth section in the angular variables,
and all its chart derivatives through order two are uniformly small on the
fixed compact chart cores. -/
theorem SimonPhysicalSlice.dividedHeight_angularChart_smallness
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (D : AnnularChartCover A) (hCs : 0 ≤ Cs (l+1)) (hε : 0 ≤ ε) (hσ : 0 ≤ σ)
    {χ : ball (0 : Vec n) τ → SmoothNormalSection A} {H : ℝ} (hH : 0 ≤ H)
    (hf : FrozenSimonHolderEstimate A hsphere k (l+1) Φ q χ σ (H*ε))
    (hχ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ)
    (c : SimonAnnularCenter n τ) (hr : c.val.1 ≤ 1) {p : Point n} (hp : p ∈ physicalAnnularBaseBall c.val) :
    (∃ u : SmoothNormalSection A, ∀ θ, (u.val θ).val = P.dividedHeight p θ) ∧
    ∀ i : Fin D.count, ∀ x ∈ closedBall (D.center i) (D.radius i), ∀ j ≤ 2,
      ‖iteratedFDeriv ℝ j (fun a => P.dividedHeight p (A.param (D.index i) a)) x‖ ≤
        (D.angularC2SobolevConstant hsphere * (Cs (l+1)+H))*ε := by
  have hM := mul_nonneg (mul_nonneg hCs hε) (Real.rpow_nonneg c.property.1.1.le σ)
  obtain ⟨u,hu,_⟩ := (P.angular_estimate c (l+1)).exists_smooth_dividedHeight hM hp (χ c.spine) (hχ c.spine)
  refine ⟨⟨u,hu⟩,fun i x hx j hj => ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (mul_nonneg (D.angularC2SobolevConstant_nonneg hsphere) (add_nonneg hCs hH)) hε)).mp
  exact (D.norm_chartJet_le_angularC2Norm (P.dividedHeight p) i hx hj).trans (P.angularC2_smallness D hCs hε hσ hf hχ c hr hp)

/-- The ordinary base derivative of the physical height is `O(ε)`, uniformly
over the link. The radial column includes the divided-height term from the
product rule; all other columns come from the radius-weighted derivative. -/
theorem SimonPhysicalSlice.norm_fderiv_height_le_of_angularC2
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (D : AnnularChartCover A) (hCs₀ : 0 ≤ Cs (l+1)) (hCs₁ : 0 ≤ Cs (l+2))
    (hε : 0 ≤ ε) (hσ : 0 ≤ σ) {χ : ball (0 : Vec n) τ → SmoothNormalSection A} {H : ℝ} (hH : 0 ≤ H)
    (hf : FrozenSimonHolderEstimate A hsphere k (l+1) Φ q χ σ (H*ε))
    (hχ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ)
    (c : SimonAnnularCenter n τ) (hr : c.val.1 ≤ 1) {p : Point n} (hp : p ∈ physicalAnnularBaseBall c.val)
    (θ : Γ) : ‖fderiv ℝ (fun x => P.height x θ) p‖ ≤
      (D.angularC2SobolevConstant hsphere * (Cs (l+2) + Cs (l+1) + H))*ε := by
  let Q (x : Point n) := P.dividedHeight x θ
  let B := D.angularC2SobolevConstant hsphere
  have hB : 0 ≤ B := D.angularC2SobolevConstant_nonneg hsphere
  have hQ : ‖Q p‖ ≤ (B * (Cs (l+1)+H))*ε := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (mul_nonneg hB (add_nonneg hCs₀ hH)) hε)).mp
      ((D.norm_apply_le_angularC2Norm (P.dividedHeight p) θ).trans (P.angularC2_smallness D hCs₀ hε hσ hf hχ c hr hp))
  have hdQ : DifferentiableAt ℝ Q p :=
    (ContinuousMap.evalCLM ℝ θ : C(Γ,Vec d) →L[ℝ] Vec d).differentiableAt.comp p
      (((P.dividedHeight_smooth_on_ball c).contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp))
  let F := ContinuousLinearMap.fst ℝ ℝ (Vec n)
  have hd := F.hasFDerivAt.smul hdQ.hasFDerivAt
  have he : (fun x => P.height x θ) =ᶠ[𝓝 p] ((fun x : Point n => x.1) • Q) := by
    filter_upwards [isOpen_ball.mem_nhds hp] with x hx
    exact (smul_inv_smul₀ (radial_pos_of_mem_physicalAnnularBaseBall c.property.1.1 hx).ne' _).symm
  have hprod : fderiv ℝ (fun x => P.height x θ) p = p.1 • fderiv ℝ Q p + F.smulRight (Q p) :=
    (hd.congr_of_eventuallyEq he).fderiv
  rw [hprod]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg hB (add_nonneg (add_nonneg hCs₁ hCs₀) hH)) hε)
  intro w
  have hb := P.angularC2_weighted_firstDerivative D hCs₁ hε c hp w
  have hbr : 0 ≤ ((B*Cs (l+2))*(ε*c.val.1^σ))*‖w‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg hB hCs₁) (mul_nonneg hε (Real.rpow_nonneg c.property.1.1.le _))) (norm_nonneg _)
  have hdw : ‖p.1 • fderiv ℝ Q p w‖ ≤ ((B*Cs (l+2))*ε)*‖w‖ := by
    refine ((ENNReal.ofReal_le_ofReal_iff hbr).mp ((D.norm_apply_le_angularC2Norm _ θ).trans hb)).trans ?_
    gcongr
    exact mul_le_of_le_one_right hε (Real.rpow_le_one c.property.1.1.le hr hσ)
  change ‖p.1 • fderiv ℝ Q p w + w.1 • Q p‖ ≤ _
  have hw₀ : ‖w.1 • Q p‖ ≤ ‖w‖*((B*(Cs (l+1)+H))*ε) := by
    rw [norm_smul]
    exact mul_le_mul (norm_fst_le w) hQ (norm_nonneg _) (norm_nonneg _)
  exact (norm_add_le (p.1 • fderiv ℝ Q p w) (w.1 • Q p)).trans
    ((add_le_add hdw hw₀).trans_eq (by change _ = ((B*(Cs (l+2)+Cs (l+1)+H))*ε)*‖w‖; ring))

end Schauder.Analyticity
