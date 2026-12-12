import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiJetSlots
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonPhysicalAngularFluxFormula

/-! # Regularity of the area covector on an embedded physical slice -/

namespace Schauder.Analyticity

open Set Metric
open scoped ContDiff

noncomputable section

open private realizedCovariantAreaFirstJet_angular_reconstruct from Schauder.Analyticity.ProjectedSystem.HighMode.SimonHeightCovectorSlots

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
  {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
  {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
  {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
  {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
  {P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q}
  {D : AnnularChartCover A} {smallness distortion : ℝ} {U : Set ↥(linkDegreeOneSubspace A k)}

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 130000 in
set_option cleanup.letToHave false in
/-- The full covariant first-jet density is smooth at the jet realized by the
embedded slice. The immersion gives positive Gram determinant at this jet. -/
theorem SimonPhysicalSlice.EmbeddedRegularSlice.contDiffAt_covariantAreaDensity_realized
    (E : P.EmbeddedRegularSlice D smallness distortion) (hk : k = l+1)
    (hU : IsOpen U) (hg : HasSimonGaugeModelGeometry A hsphere k n U v)
    (p : SimonAnnularCenter n τ) (hb : (P.gauge p.val).2 ∈ U)
    (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source) :
    ContDiffAt ℝ ∞ (simonCovariantAreaFirstJetDensity (n := n) A v hk i x)
      (P.realizedCovariantAreaFirstJet i p.val x) := by
  let J := SimonAreaFirstJet ↥(linkDegreeOneSubspace A k) n d l
  let j := P.realizedCovariantAreaFirstJet i p.val x
  let pr (y : Vec l) := (sphericalNormalFiber Γ (A.param i y)).starProjection
  let L := (fderiv ℝ pr x).flip
  let raw (u : J) : J := (u.1,u.2.1,u.2.2.1,u.2.2.2.1,u.2.2.2.2.1,L u.2.2.2.1 + u.2.2.2.2.2)
  have hq : ContDiffAt ℝ ∞ (fun u : J => u.2.2.2.1) j := by fun_prop
  have hw : ContDiffAt ℝ ∞ (fun u : J => L u.2.2.2.1 + u.2.2.2.2.2) j :=
    ((L.contDiff.contDiffAt).comp j hq).add (by fun_prop)
  have hraw : ContDiffAt ℝ ∞ raw j := contDiffAt_fst.prodMk
    (contDiffAt_snd.fst.prodMk (contDiffAt_snd.snd.fst.prodMk
      (hq.prodMk (contDiffAt_snd.snd.snd.snd.fst.prodMk hw))))
  let T := simonEuclideanChartCoords n hk
  let z := T.symm (p.val,x)
  have hT : simonEuclideanChartCoords n hk z = (p.val,x) := T.apply_symm_apply _
  have hz : z ∈ simonEuclideanChartSource A n τ hk i := by
    change simonEuclideanChartCoords n hk z ∈ _ ×ˢ _
    rw [hT]
    exact ⟨p.property,hx⟩
  have hb' : (P.gauge (simonEuclideanChartCoords n hk z).1).2 ∈ U := by rwa [hT]
  have hframe := P.regularChartJacobian_euclideanLinkChart_eq_jetDensity hk i hU hg hz hb'
  dsimp only at hframe
  rw [hT] at hframe
  have hpos := regularChartJacobian_pos _ (P.euclideanLinkChart_smooth_fullRank hk i (E.smooth_immersion i) hz).2
  rw [hframe] at hpos
  have harea : 0 < simonAreaFirstJetDensity A v hk i x (raw j) := by
    change 0 < simonSliceEuclideanJetDensity A v hk i x _ _ _ _ _
      ((fderiv ℝ pr x).flip (P.dividedHeight p.val (A.param i x)) +
        (pr x).comp (fderiv ℝ (fun y => P.dividedHeight p.val (A.param i y)) x)) / _
    rw [realizedCovariantAreaFirstJet_angular_reconstruct P i p x hx]
    exact div_pos (pos_of_mul_pos_right hpos (pow_nonneg p.property.1.1.le _))
      (Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos)
  exact (hg.contDiffAt_simonAreaFirstJetDensity_of_pos hU hk i hx (raw j) hb harea).comp j hraw

end
end Schauder.Analyticity
