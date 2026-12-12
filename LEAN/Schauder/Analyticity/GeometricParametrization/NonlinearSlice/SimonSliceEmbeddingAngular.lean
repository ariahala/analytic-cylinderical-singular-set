import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkChartChordLipschitz
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonSliceEmbeddingModelEstimates
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonAngularC2BaseDerivatives
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonPhysicalGaugeSmallness
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonSliceRegularImage

/-! # Angular Lipschitz estimate for the reconstructed physical parametrization -/

namespace Schauder.Analyticity

open Set Metric
open scoped ContDiff

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {D : AnnularChartCover A} {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}

private theorem chartError_chord {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ↥(linkDegreeOneSubspace A k) → Γ → E) {r K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ i : Fin D.count, ParameterChartErrorBounds (fun b x => f b (A.param (D.index i) x)) r
      (closedBall (D.center i) (2*D.radius i)) K)
    {b : ↥(linkDegreeOneSubspace A k)} (hb : b ∈ closedBall 0 r) (θ φ : Γ) :
    dist (f b θ) (f b φ) ≤ (D.chordLipschitzConstant*(K*‖b‖))*dist θ φ := by
  have hsub (i) : ball (D.center i) (D.radius i) ⊆ closedBall (D.center i) (2*D.radius i) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith only [(D.good i).1]))
  apply D.dist_le_chordLipschitzConstant_mul _ (mul_nonneg hK (norm_nonneg _))
  · intro a
    obtain ⟨i,x,hx,he⟩ := D.covers a
    rw [← he]
    exact (hf i).value b hb x (hsub i hx)
  · intro i x hx
    have h := ((hf i).smooth b hb x (hsub i hx)).comp x (contDiffAt_const.prodMk contDiffAt_id)
    exact (h.differentiableAt (by simp)).differentiableWithinAt
  · intro i x hx
    exact (hf i).angular b hb x (hsub i hx)

/-- Both angular model fields have a small Lipschitz error in the ambient
chord distance, uniformly across the different coordinate charts. -/
theorem SimonSliceEmbeddingModelBounds.angular_chord
    {r K : ℝ} (hm : SimonSliceEmbeddingModelBounds D v r K) (hK : 0 ≤ K)
    {b : ↥(linkDegreeOneSubspace A k)} (hb : b ∈ closedBall 0 r) (θ φ : Γ) :
    let B := (D.chordLipschitzConstant*(K*‖b‖))*dist θ φ
    dist (linkDirection (v b) θ - θ.val) (linkDirection (v b) φ - φ.val) ≤ B ∧
    dist (linkPolarNormalTransportAt (v b) θ) (linkPolarNormalTransportAt (v b) φ) ≤ B := by
  refine ⟨chartError_chord (D := D) (fun b a => linkDirection (v b) a - a.val) hK hm.direction hb θ φ,?_⟩
  simpa only [dist_sub_right] using
    chartError_chord (D := D) (fun b a => linkPolarNormalTransportAt (v b) a - 1) hK hm.transport hb θ φ

/-- The actual angular increment after subtracting the model ray.
The two slopes measure the label size and the angular C¹ norm of the divided height. -/
theorem dist_slicePoint_angular_error_le
    {r K G Q ε : ℝ} (hm : SimonSliceEmbeddingModelBounds D v r K)
    (hK : 0 ≤ K) {p : Point n} (hp : 0 < p.1)
    (V : Point n → C(Γ,Vec d)) (g : Point n → Vec d × ↥(linkDegreeOneSubspace A k))
    (hb : (g p).2 ∈ closedBall 0 r) (hsize : ‖(g p).2‖ ≤ G*ε) (hb₁ : ‖(g p).2‖ ≤ 1)
    (hval : ∀ θ, ‖V p θ‖ ≤ (Q*ε)*p.1)
    (hinc : ∀ θ φ, dist (V p θ) (V p φ) ≤ (D.chordLipschitzConstant*(Q*ε))*(p.1*dist θ φ))
    (θ φ : Γ) :
    dist ((simonSlicePoint v V g p θ).1-p.1•θ.val) ((simonSlicePoint v V g p φ).1-p.1•φ.val) ≤
      (D.chordLipschitzConstant*(K*G+(1+2*K)*Q)*ε)*(p.1*dist θ φ) := by
  let b := (g p).2
  let E (a : Γ) := linkDirection (v b) a - a.val
  let T (a : Γ) := linkPolarNormalTransportAt (v b) a
  let L := D.chordLipschitzConstant
  have hL : 0 ≤ L := zero_le_one.trans D.one_le_chordLipschitzConstant
  have he (a : Γ) : (simonSlicePoint v V g p a).1-p.1•a.val = (g p).1 + p.1 • E a + T a (V p a) := by
    dsimp only [simonSlicePoint,E,T,b]
    rw [smul_sub]
    abel
  obtain ⟨heθ,htθ⟩ := hm.angular_chord hK hb θ φ
  have hE : dist (E θ) (E φ) ≤ (L*(K*(G*ε)))*dist θ φ := le_trans heθ (by gcongr)
  have hT : dist (T θ) (T φ) ≤ (L*K)*dist θ φ := htθ.trans (by
    have hk := mul_le_mul_of_nonneg_left hb₁ hK
    rw [mul_one] at hk
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hL) dist_nonneg)
  have hTθ : ‖T θ‖ ≤ 1+K := (hm.transport_norm_le hb θ).trans (by
    have hk := mul_le_mul_of_nonneg_left hb₁ hK
    rw [mul_one] at hk
    linarith only [hk])
  have hd (F F' : Vec d →L[ℝ] Vec d) (x y : Vec d) :
      dist (F x) (F' y) ≤ ‖F‖*dist x y + dist F F'*‖y‖ := by
    simp only [dist_eq_norm]
    have heq : F x-F' y = F (x-y) + (F-F') y := by rw [map_sub,sub_apply]; abel
    rw [heq]
    exact (norm_add_le ..).trans (add_le_add (F.le_opNorm _) ((F-F').le_opNorm _))
  rw [he θ,he φ]
  have hadd := dist_add_add_le ((g p).1 + p.1 • E θ) (T θ (V p θ))
    ((g p).1 + p.1 • E φ) (T φ (V p φ))
  refine hadd.trans ?_
  rw [dist_add_left,dist_smul₀,Real.norm_of_nonneg hp.le]
  refine (add_le_add (mul_le_mul_of_nonneg_left hE hp.le)
    ((hd _ _ _ _).trans (add_le_add (mul_le_mul hTθ (hinc θ φ) dist_nonneg (by positivity))
      (mul_le_mul hT (hval φ) (norm_nonneg _) (by positivity))))).trans_eq ?_
  dsimp only [L]
  ring

variable [CompactSpace Γ] {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {bounds : ℕ → ℝ → ℝ} {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

/-- At fixed radius and spine the angular error relative to the model cone has
ambient chord Lipschitz constant at most a model factor times the radius times ε. -/
theorem SimonPhysicalSlice.angular_transverseError_le
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (D : AnnularChartCover A) {r K : ℝ} (hm : SimonSliceEmbeddingModelBounds D v r K)
    (hr₁ : r ≤ 1) (hK : 0 ≤ K) (hτ₁ : τ ≤ 1) (hσ : 0 ≤ σ) (hε : 0 ≤ ε)
    (hC : 0 ≤ C) (hCs : 0 ≤ Cs (l+1)) {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    {H : ℝ} (hH : 0 ≤ H) (hχ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ)
    (hf : FrozenSimonHolderEstimate A hsphere k (l+1) Φ q χ σ (H*ε))
    (hsmall : (H+2*C)*ε ≤ r) (c : SimonAnnularCenter n τ) (θ φ : Γ) :
    let L := H+2*C
    let V := D.angularC2SobolevConstant hsphere * (Cs (l+1)+H)
    dist ((simonSlicePoint v P.height P.gauge c.val θ).1 - c.val.1 • θ.val)
      ((simonSlicePoint v P.height P.gauge c.val φ).1 - c.val.1 • φ.val) ≤
      (D.chordLipschitzConstant*(K*L+(1+2*K)*V)*ε)*(c.val.1*dist θ φ) := by
  intro L V
  have hV : 0 ≤ V := mul_nonneg (D.angularC2SobolevConstant_nonneg hsphere) (add_nonneg hCs hH)
  have hc₁ : c.val.1 ≤ 1 := by linarith only [c.property.1.2,hτ₁]
  have hp : c.val ∈ physicalAnnularBaseBall c.val := mem_ball_self (by change 0 < c.val.1/8; positivity [c.property.1.1])
  have hg := P.gaugeSmallness hτ₁ hσ hε hC hf c.spine c.property.1
  have hb : ‖(P.gauge c.val).2‖ ≤ L*ε := by
    exact (le_add_of_nonneg_left (div_nonneg (norm_nonneg _) c.property.1.1.le)).trans hg
  have hval (a : Γ) := P.norm_height_le_of_angularC2_smallness D hCs hε hσ hH hf hχ c hc₁ a
  apply dist_slicePoint_angular_error_le hm hK c.property.1.1 P.height P.gauge
    (mem_closedBall_zero_iff.mpr (hb.trans hsmall)) hb (hb.trans (hsmall.trans hr₁)) hval
  intro a a'
  obtain ⟨⟨u,hu⟩,hjet⟩ := P.dividedHeight_angularChart_smallness D hCs hε hσ hH hf hχ c hc₁ hp
  have hsup (z : Γ) : ‖P.dividedHeight c.val z‖ ≤ V*ε :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hV hε)).mp
      ((D.norm_apply_le_angularC2Norm _ z).trans (P.angularC2_smallness D hCs hε hσ hf hχ c hc₁ hp))
  have hdiff (i : Fin D.count) : DifferentiableOn ℝ (fun z => P.dividedHeight c.val (A.param (D.index i) z))
      (ball (D.center i) (D.radius i)) := by
    have hdom : ball (D.center i) (D.radius i) ⊆ (A.param (D.index i)).source :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith only [(D.good i).1]))).trans (D.good i).2
    have heq : (fun z => P.dividedHeight c.val (A.param (D.index i) z)) =
        (fun z => (u.val (A.param (D.index i) z)).val) := funext fun z => (hu _).symm
    rw [heq]
    exact ((u.property _ 1).differentiableOn one_ne_zero).mono hdom
  have hi := D.dist_le_chordLipschitzConstant_mul (P.dividedHeight c.val) (mul_nonneg hV hε) hsup hdiff
    (fun i x hx => by simpa only [norm_iteratedFDeriv_one] using hjet i x (ball_subset_closedBall hx) 1 (by decide)) a a'
  have he (z : Γ) : P.height c.val z = c.val.1 • P.dividedHeight c.val z :=
    (smul_inv_smul₀ c.property.1.1.ne' _).symm
  rw [he a,he a',dist_smul₀,Real.norm_of_nonneg c.property.1.1.le]
  exact (mul_le_mul_of_nonneg_left hi c.property.1.1.le).trans_eq (by ring)

end Schauder.Analyticity
