import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonLabelJetDensity

/-! # Fréchet derivatives in the independent center and scaled label columns -/

namespace Schauder.Analyticity

open Set Metric

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The rank-one translation-frame update as a continuous linear function of
the transverse column increment. -/
def simonTranslationFrameVariationLinear (hk : k = l+1) (j : Fin (n+1)) :
    Vec d →L[ℝ] (Vec (k+n) →L[ℝ] Vec (d+n)) :=
  let T := simonEuclideanChartCoords n hk
  let π := (ContinuousLinearMap.fst ℝ (Point n) (Vec l)).comp T.toContinuousLinearMap
  let I := (splitCoords d n).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (Vec d) (Vec n))
  (ContinuousLinearMap.smulRightL ℝ (Vec (k+n)) (Vec (d+n))
    ((simonBaseCoordinate n j).comp π)).comp I

@[simp] theorem simonTranslationFrameVariationLinear_apply
    (hk : k = l+1) (j : Fin (n+1)) (w : Vec d) :
    simonTranslationFrameVariationLinear hk j w = simonTranslationFrameVariation hk w j := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear map from a scaled label-column increment to its transverse
displacement. -/
def simonLabelJetColumnDisplacementLinear (v : E → NormalSection Γ) (θ : Γ)
    (β : E) (q : Vec d) : E →L[ℝ] Vec d :=
  fderiv ℝ (fun b => linkDirection (v b) θ) β +
    (ContinuousLinearMap.apply ℝ (Vec d) q).comp
      (fderiv ℝ (fun b => linkPolarNormalTransportAt (v b) θ) β)

@[simp] theorem simonLabelJetColumnDisplacementLinear_apply
    (v : E → NormalSection Γ) (θ : Γ) (β : E) (q : Vec d) (u : E) :
    simonLabelJetColumnDisplacementLinear v θ β q u = simonLabelJetColumnDisplacement v θ β q u := rfl

section Physical

variable [CompactSpace Γ] {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
variable (hk : k = l+1) (i : Fin A.count) (j : Fin (n+1))
variable {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
  (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v)
variable {p : Point n} (hp : p ∈ Ioo 0 (τ/16) ×ˢ ball 0 τ)
variable {x : Vec l} (hx : x ∈ (A.param i).source) (hb : (P.gauge p).2 ∈ U)

include hU hmodel hp hx hb in
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 700000 in
private theorem translationJetDensityPath_one_eq_rawAffine (w : Vec d) :
    P.translationJetDensityPath hk i j p x w 1 =
      regularChartJacobian
        (fderiv ℝ (P.euclideanLinkChart hk i) ((simonEuclideanChartCoords n hk).symm (p,x)) +
          simonTranslationFrameVariation hk w j) /
      (p.1 ^ l * Real.sqrt (linkChartMetric (A.param i) x).det) := by
  let T := simonEuclideanChartCoords n hk
  let z := T.symm (p,x)
  let F := fderiv ℝ (P.euclideanLinkChart hk i) z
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
  have hL : L.comp (simonEuclideanAngularDilation n hk p.1) = F := by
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
  have hshift :
      simonSliceEuclideanJetDensity A v hk i x (P.gauge p).2
        (a + (1 : ℝ) • (simonBaseCoordinate n j).smulRight w) t q₀ h w₀ =
          regularChartJacobian (L + W) := by
    have heq :
        simonSliceEuclideanJetFrame A v hk i x (P.gauge p).2
          (a + (1 : ℝ) • (simonBaseCoordinate n j).smulRight w) t q₀ h w₀ =
          (fun b : Fin (k+n) => (L + W) (EuclideanSpace.single b 1)) := by
      funext b
      rw [simonSliceEuclideanJetFrame_add_translationColumn, hframe, one_smul]
      rfl
    unfold simonSliceEuclideanJetDensity regularChartJacobian
    rw [heq]
  have hcomp : (L + W).comp (simonEuclideanAngularDilation n hk p.1) = F + W := by
    rw [ContinuousLinearMap.add_comp, hL, simonTranslationFrameVariation_comp_angularDilation]
  change simonSliceEuclideanJetDensity A v hk i x (P.gauge p).2
        (a + (1 : ℝ) • (simonBaseCoordinate n j).smulRight w) t q₀ h w₀ / m =
    regularChartJacobian (F + W) / (p.1 ^ l * m)
  rw [hshift, ← hcomp, regularChartJacobian_comp_simonEuclideanAngularDilation hk hr.le,
    mul_div_mul_left _ _ (pow_ne_zero _ hr.ne')]

include hU hmodel hp hx hb in
set_option synthInstance.maxHeartbeats 100000 in
/-- The Fréchet derivative in the independent vector-valued center column.
Evaluating this linear map on a transverse vector gives the raw translation
flux divided by the radial and reference-link volume factors. -/
theorem hasFDerivAt_translationJetColumn
    (hRank : Function.Injective (fderiv ℝ (P.euclideanLinkChart hk i)
      ((simonEuclideanChartCoords n hk).symm (p,x)))) :
    HasFDerivAt (fun w => P.translationJetDensityPath hk i j p x w 1)
      (((p.1 ^ l * Real.sqrt (linkChartMetric (A.param i) x).det)⁻¹ : ℝ) •
        (fderiv ℝ regularChartJacobian (fderiv ℝ (P.euclideanLinkChart hk i)
          ((simonEuclideanChartCoords n hk).symm (p,x)))).comp
          (simonTranslationFrameVariationLinear hk j)) 0 := by
  let F := fderiv ℝ (P.euclideanLinkChart hk i) ((simonEuclideanChartCoords n hk).symm (p,x))
  let W : Vec d →L[ℝ] (Vec (k+n) →L[ℝ] Vec (d+n)) := simonTranslationFrameVariationLinear hk j
  let m := p.1 ^ l * Real.sqrt (linkChartMetric (A.param i) x).det
  let f (w : Vec d) := F + W w
  have hf : HasFDerivAt f W 0 := (W.hasFDerivAt (x := 0)).const_add F
  have hzero : f 0 = F := by simp only [f, map_zero, add_zero]
  have hJ : HasFDerivAt regularChartJacobian (fderiv ℝ regularChartJacobian F) (f 0) := by
    rw [hzero]
    exact (analyticAt_regularChartJacobian hRank).differentiableAt.hasFDerivAt
  have h := (hJ.comp (0 : Vec d) hf).const_smul m⁻¹
  apply h.congr_of_eventuallyEq
  filter_upwards with w
  rw [P.translationJetDensityPath_one_eq_rawAffine hk i j hU hmodel hp hx hb w]
  change regularChartJacobian (F + simonTranslationFrameVariation hk w j) / m =
    m⁻¹ * regularChartJacobian (F + W w)
  rw [show W w = simonTranslationFrameVariation hk w j from rfl, div_eq_mul_inv, mul_comm]

include hU hmodel hp hx hb in
set_option synthInstance.maxHeartbeats 100000 in
/-- The Fréchet derivative in the independent scaled label column is the
translation-column derivative composed with the induced transverse displacement. -/
theorem hasFDerivAt_labelJetColumn
    (hRank : Function.Injective (fderiv ℝ (P.euclideanLinkChart hk i)
      ((simonEuclideanChartCoords n hk).symm (p,x)))) :
    HasFDerivAt (fun u => P.labelJetDensityPath hk i j p x u 1)
      ((((p.1 ^ l * Real.sqrt (linkChartMetric (A.param i) x).det)⁻¹ : ℝ) •
        (fderiv ℝ regularChartJacobian (fderiv ℝ (P.euclideanLinkChart hk i)
          ((simonEuclideanChartCoords n hk).symm (p,x)))).comp
          (simonTranslationFrameVariationLinear hk j)).comp
            (simonLabelJetColumnDisplacementLinear v (A.param i x) (P.gauge p).2
              (P.dividedHeight p (A.param i x)))) 0 := by
  let B := simonLabelJetColumnDisplacementLinear v (A.param i x) (P.gauge p).2
    (P.dividedHeight p (A.param i x))
  have h := P.hasFDerivAt_translationJetColumn hk i j hU hmodel hp hx hb hRank
  have h₀ : B (0 : ↥(linkDegreeOneSubspace A k)) = 0 := map_zero B
  have h' := (h₀.symm ▸ h).comp _ (B.hasFDerivAt (x := 0))
  apply h'.congr_of_eventuallyEq
  filter_upwards with u
  rw [P.labelJetDensityPath_eq_translationJetDensityPath]
  rfl

end SimonPhysicalSlice

end Physical

end

end Schauder.Analyticity
