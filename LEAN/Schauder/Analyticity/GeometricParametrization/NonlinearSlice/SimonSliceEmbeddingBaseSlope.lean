import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonAngularC2BaseDerivatives
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonSliceComparableRadii
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonSliceEmbeddingBaseDerivative

/-! # The base slope of the realized Simon parametrization -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

/-- Coefficient of the base slope for link model constant `K`, gauge bound
`L`, normalized height bound `V`, and physical height derivative bound `W`. -/
def simonSliceBaseSlopeConstant (K L V W : ℝ) : ℝ :=
  L+2*K*L+(1+K)*W+K*L*V

set_option cleanup.letToHave false in
/-- The radial and axial derivatives of the transverse parametrization error
are bounded by a model-dependent multiple of the smallness parameter on the
whole base of annular centers. -/
theorem SimonPhysicalSlice.baseDerivative_transverseError_le
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (D : AnnularChartCover A) {r K : ℝ} (hmodel : SimonSliceEmbeddingModelBounds D v r K)
    (hr₁ : r ≤ 1) (hK : 0 ≤ K) (hτ₁ : τ ≤ 1) (hσ : 0 ≤ σ) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hC : 0 ≤ C) (hCs₀ : 0 ≤ Cs (l+1)) (hCs₁ : 0 ≤ Cs (l+2))
    {χ : ball (0 : Vec n) τ → SmoothNormalSection A} {H : ℝ} (hH : 0 ≤ H)
    (hχ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ)
    (hf : FrozenSimonHolderEstimate A hsphere k (l+1) Φ q χ σ (H*ε))
    (hsmall : (H+2*C)*ε ≤ r) (c : SimonAnnularCenter n τ) (θ : Γ) :
    let L := H+2*C
    let V := D.angularC2SobolevConstant hsphere * (Cs (l+1)+H)
    let W := D.angularC2SobolevConstant hsphere * (Cs (l+2)+Cs (l+1)+H)
    DifferentiableAt ℝ (simonSliceTransverseError v P.height P.gauge θ) c.val ∧
      ‖fderiv ℝ (simonSliceTransverseError v P.height P.gauge θ) c.val‖ ≤
        simonSliceBaseSlopeConstant K L V W * ε := by
  intro L V W
  have hr : 0 < c.val.1 := c.property.1.1
  have hr1 : c.val.1 ≤ 1 := by linarith only [c.property.1.2,hτ₁]
  have hp : c.val ∈ physicalAnnularBaseBall c.val := mem_ball_self (div_pos hr (by norm_num))
  have ho := isOpen_iUnion_physicalAnnularBaseBall (fun c : SimonAnnularCenter n τ => c.val)
  have hmem := ho.mem_nhds (mem_iUnion.mpr ⟨c,hp⟩)
  have hg := (P.gauge_smooth.contDiffAt hmem).differentiableAt (by simp)
  have hh : DifferentiableAt ℝ (fun z => P.height z θ) c.val :=
    (ContinuousMap.evalCLM ℝ θ : C(Γ,Vec d) →L[ℝ] Vec d).differentiableAt.comp c.val
      ((P.height_smooth.contDiffAt hmem).differentiableAt (by simp))
  let B := (P.gauge c.val).2
  let dA := ‖fderiv ℝ (Prod.fst ∘ P.gauge) c.val‖
  let dB := ‖fderiv ℝ (Prod.snd ∘ P.gauge) c.val‖
  let dV := ‖fderiv ℝ (fun z => P.height z θ) c.val‖
  have hL : 0 ≤ L := add_nonneg hH (mul_nonneg (by norm_num) hC)
  have hV : 0 ≤ V := mul_nonneg (D.angularC2SobolevConstant_nonneg hsphere) (add_nonneg hCs₀ hH)
  have hsize := P.gaugeSmallness hτ₁ hσ hε hC hf c.spine c.property.1
  have hb : ‖B‖ ≤ L*ε := (le_add_of_nonneg_left (div_nonneg (norm_nonneg _) hr.le)).trans hsize
  have hb₁ := (hb.trans hsmall).trans hr₁
  obtain ⟨hd,ht⟩ := hmodel.baseDerivative_le P.height P.gauge θ hr.le
    (mem_closedBall_zero_iff.mpr (hb.trans hsmall)) hg hh
  refine ⟨hd,ht.trans ?_⟩
  have hs := P.gaugeSlopeSmallness hτ₁ hσ hε hC hf c
  have hdB : 0 ≤ dB := norm_nonneg (fderiv ℝ (Prod.snd ∘ P.gauge) c.val)
  have hda : dA ≤ L*ε := (le_add_of_nonneg_right (mul_nonneg hr.le hdB)).trans hs
  have hdb : c.val.1*dB ≤ L*ε := (le_add_of_nonneg_left (norm_nonneg _)).trans hs
  have hv := P.norm_height_le_of_angularC2_smallness D hCs₀ hε hσ hH hf hχ c hr1 θ
  have hdv : dV ≤ W*ε := P.norm_fderiv_height_le_of_angularC2 D hCs₀ hCs₁ hε hσ hH hf hχ c hr1 hp θ
  have hdir : c.val.1*(K*dB)+K*‖B‖ ≤ (2*K*L)*ε := by
    rw [mul_left_comm]
    exact (add_le_add (mul_le_mul_of_nonneg_left hdb hK) (mul_le_mul_of_nonneg_left hb hK)).trans_eq (by ring)
  have hTop : 1+K*‖B‖ ≤ 1+K := add_le_add le_rfl (mul_le_of_le_one_right hK hb₁)
  have htV : (1+K*‖B‖)*dV ≤ (1+K)*W*ε :=
    (mul_le_mul hTop hdv (norm_nonneg (fderiv ℝ (fun z => P.height z θ) c.val))
      (add_nonneg zero_le_one hK)).trans_eq (mul_assoc _ _ _).symm
  have htB : (K*dB)*‖P.height c.val θ‖ ≤ (K*L*V)*ε := by
    calc
      _ ≤ (K*dB)*((V*ε)*c.val.1) :=
        mul_le_mul_of_nonneg_left hv (mul_nonneg hK hdB)
      _ = (K*(V*ε))*(c.val.1*dB) := by ring
      _ ≤ (K*(V*ε))*(L*ε) := mul_le_mul_of_nonneg_left hdb (mul_nonneg hK (mul_nonneg hV hε))
      _ = ((K*L*V)*ε)*ε := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (mul_nonneg (mul_nonneg hK hL) hV) hε) hε₁
  exact (add_le_add (add_le_add hda hdir) (add_le_add htV htB)).trans_eq
    (by dsimp only [simonSliceBaseSlopeConstant]; ring)

end Schauder.Analyticity
