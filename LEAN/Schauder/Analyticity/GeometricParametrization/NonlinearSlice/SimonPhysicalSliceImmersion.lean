import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonPhysicalSliceEmbedding
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonSliceImmersion
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonSliceJointSmooth

/-! # The realized physical Simon parametrization is a smooth immersion -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

set_option cleanup.letToHave false in
/-- The physical map in every local link chart is smooth and has injective
derivative throughout the punctured base of annular centers. Both conclusions
concern the parametrization built from the given realized slice. -/
theorem SimonPhysicalSlice.injective_fderiv_simonSlicePoint_chart
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U) (hgeom : HasSimonGaugeModelGeometry A hsphere k n U v)
    (D : AnnularChartCover A) {r K : ℝ} (hm : SimonSliceEmbeddingModelBounds D v r K)
    (hrU : closedBall 0 r ⊆ U) (hr₁ : r ≤ 1) (hK : 0 ≤ K) (hτ₁ : τ ≤ 1)
    (hσ : 0 ≤ σ) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hC : 0 ≤ C) (hCs : ∀ s, 0 ≤ Cs s)
    {χ : ball (0 : Vec n) τ → SmoothNormalSection A} {H : ℝ} (hH : 0 ≤ H)
    (hχ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ)
    (hf : FrozenSimonHolderEstimate A hsphere k (l+1) Φ q χ σ (H*ε))
    (hsmall : (H+2*C)*ε ≤ r) (hd : simonSliceDistortionConstant D hsphere K C H Cs*ε ≤ 1/2)
    (i : Fin A.count) (p : SimonAnnularCenter n τ) {x : Vec l} (hx : x ∈ (A.param i).source) :
    let F := fun z : Point n × Vec l => simonSlicePoint v P.height P.gauge z.1 (A.param i z.2)
    ContDiffAt ℝ ∞ F (p.val,x) ∧ Function.Injective (fderiv ℝ F (p.val,x)) := by
  intro F
  let S := Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_ball
  have hO := hS.prod (A.param i).open_source
  have hAt := (P.contDiffOn_simonSlicePoint_chart_simonBase hU hgeom hrU hτ₁ hσ hε hC hf hsmall i).contDiffAt
    (hO.mem_nhds (show (p.val,x) ∈ S ×ˢ (A.param i).source from ⟨p.property,hx⟩))
  refine ⟨hAt,?_⟩
  exact injective_fderiv_simonChart_of_distortion hsphere hS (fun _ hp => hp.1.1)
    (simonSlicePoint v P.height P.gauge) hd
    (P.slicePoint_distortion D hm hr₁ hK hτ₁ hσ hε hε₁ hC hCs hH hχ hf hsmall)
    i p.property hx (hAt.differentiableAt (by simp))

end Schauder.Analyticity
