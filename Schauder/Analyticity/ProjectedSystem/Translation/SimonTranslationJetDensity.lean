import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonSliceBaseJetVariation
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationCurrent

/-! # The translation current as a derivative in the independent center jet -/

namespace Schauder.Analyticity

open Set Metric

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

/-- The intrinsic area density when the single independent center-jet column
`∂_j A` is replaced by `∂_j A + s w`. All other jets and the reference link
metric are fixed. -/
def translationJetDensityPath (hk : k = l+1) (i : Fin A.count) (j : Fin (n+1))
    (p : Point n) (x : Vec l) (w : Vec d) (s : ℝ) : ℝ :=
  simonSliceEuclideanJetDensity A v hk i x (P.gauge p).2
    (fderiv ℝ (fun y => (P.gauge y).1) p + s • (simonBaseCoordinate n j).smulRight w)
    (p.1 • fderiv ℝ (fun y => (P.gauge y).2) p) (P.dividedHeight p (A.param i x))
    (fderiv ℝ (fun y => P.height y (A.param i x)) p)
    (fderiv ℝ (fun y => P.dividedHeight p (A.param i y)) x) /
      Real.sqrt (linkChartMetric (A.param i) x).det

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 700000 in
/-- The weighted chart translation flux is the derivative in that independent
center jet, multiplied by the conical radial power and the chart volume
density of the reference link. -/
theorem hasDerivAt_translationJetDensityPath
    (hk : k = l+1) (i : Fin A.count) (j : Fin (n+1))
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v)
    {p : Point n} (hp : p ∈ Ioo 0 (τ/16) ×ˢ ball 0 τ)
    {x : Vec l} (hx : x ∈ (A.param i).source) (hb : (P.gauge p).2 ∈ U)
    (hRank : Function.Injective (fderiv ℝ (P.euclideanLinkChart hk i)
      ((simonEuclideanChartCoords n hk).symm (p,x)))) (w : Vec d) :
    HasDerivAt (P.translationJetDensityPath hk i j p x w)
      (P.translationCellFlux hk w i j (p,x) /
        (p.1 ^ l * Real.sqrt (linkChartMetric (A.param i) x).det)) 0 := by
  let T := simonEuclideanChartCoords n hk
  let z := T.symm (p,x)
  let L := P.euclideanNormalizedDifferential hk i z
  let W := simonTranslationFrameVariation hk w j
  let m := Real.sqrt (linkChartMetric (A.param i) x).det
  have hT : simonEuclideanChartCoords n hk z = (p,x) := T.apply_symm_apply _
  have hz : z ∈ simonEuclideanChartSource A n τ hk i := by
    change simonEuclideanChartCoords n hk z ∈ (Ioo 0 (τ/16) ×ˢ ball 0 τ) ×ˢ (A.param i).source
    rw [hT]
    exact ⟨hp,hx⟩
  have hb' : (P.gauge (simonEuclideanChartCoords n hk z).1).2 ∈ U := by rwa [hT]
  have hr : 0 < p.1 := hp.1.1
  have hL : L.comp (simonEuclideanAngularDilation n hk p.1) =
      fderiv ℝ (P.euclideanLinkChart hk i) z := by
    unfold L euclideanNormalizedDifferential
    rw [hT]
    exact comp_simonEuclideanAngularDilation_inv hk hr.ne' _
  let a := fderiv ℝ (fun y => (P.gauge y).1) p
  let t := p.1 • fderiv ℝ (fun y => (P.gauge y).2) p
  let q₀ := P.dividedHeight p (A.param i x)
  let h := fderiv ℝ (fun y => P.height y (A.param i x)) p
  let w₀ := fderiv ℝ (fun y => P.dividedHeight p (A.param i y)) x
  have hframe (b : Fin (k+n)) :
      simonSliceEuclideanJetFrame A v hk i x (P.gauge p).2 a t q₀ h w₀ b =
        L (EuclideanSpace.single b 1) := by
    have hc := P.euclideanNormalizedDifferential_apply hk i hU hmodel hz hb' (EuclideanSpace.single b 1)
    dsimp only at hc
    rw [hT] at hc
    simpa only [simonSliceEuclideanJetFrame, a, t, q₀, h, w₀, L, smul_apply] using hc.symm
  have hpath : P.translationJetDensityPath hk i j p x w =
      fun s => regularChartJacobian (L + s • W) / m := by
    funext s
    change simonSliceEuclideanJetDensity A v hk i x (P.gauge p).2
      (a + s • (simonBaseCoordinate n j).smulRight w) t q₀ h w₀ / m = _
    have hs :
        simonSliceEuclideanJetFrame A v hk i x (P.gauge p).2
          (a + s • (simonBaseCoordinate n j).smulRight w) t q₀ h w₀ =
          (fun b : Fin (k+n) => (L + s • W) (EuclideanSpace.single b 1)) := by
      funext b
      rw [simonSliceEuclideanJetFrame_add_translationColumn, hframe]
      rfl
    unfold simonSliceEuclideanJetDensity regularChartJacobian
    rw [hs]
  have hi : Function.Injective (L.comp (simonEuclideanAngularDilation n hk p.1)) := by rwa [hL]
  have hder := hasDerivAt_regularChartJacobian_affineNormalizedFrame hk hr L W
    (simonTranslationFrameVariation_comp_angularDilation hk w j p.1) hi m
  rw [hL] at hder
  rw [hpath]
  exact hder

/-- The ordinary directional derivative of the intrinsic density recovers the
translation flux with both reference volume weights restored. -/
theorem translationCellFlux_eq_jetDeriv
    (hk : k = l+1) (i : Fin A.count) (j : Fin (n+1))
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v)
    {p : Point n} (hp : p ∈ Ioo 0 (τ/16) ×ˢ ball 0 τ)
    {x : Vec l} (hx : x ∈ (A.param i).source) (hb : (P.gauge p).2 ∈ U)
    (hRank : Function.Injective (fderiv ℝ (P.euclideanLinkChart hk i)
      ((simonEuclideanChartCoords n hk).symm (p,x)))) (w : Vec d) :
    P.translationCellFlux hk w i j (p,x) =
      p.1 ^ l * Real.sqrt (linkChartMetric (A.param i) x).det *
        deriv (P.translationJetDensityPath hk i j p x w) 0 := by
  rw [(P.hasDerivAt_translationJetDensityPath hk i j hU hmodel hp hx hb hRank w).deriv]
  have hr : 0 < p.1 ^ l := pow_pos hp.1.1 _
  have hg := Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos
  exact (mul_div_cancel₀ _ (mul_pos hr hg).ne').symm

end SimonPhysicalSlice

end

end Schauder.Analyticity
