import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationJetDensity

/-! # The principal derivative in the independent scaled label jet -/

namespace Schauder.Analyticity

open Set Metric

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The transverse column change produced by a direction in the scaled label
jet, with the label and the divided height fixed. -/
def simonLabelJetColumnDisplacement (v : E → NormalSection Γ) (θ : Γ)
    (β : E) (q : Vec d) (u : E) : Vec d :=
  fderiv ℝ (fun b => linkDirection (v b) θ) β u +
    fderiv ℝ (fun b => linkPolarNormalTransportAt (v b) θ) β u q

set_option synthInstance.maxHeartbeats 100000 in
private theorem simonSliceBaseTangent_add_labelJetColumn
    (v : E → NormalSection Γ) (θ : Γ) (β : E) (a : Vec d) (t : E)
    (q h : Vec d) (z : Point n) (s : ℝ) (u : E) :
    simonSliceBaseTangent v θ β a (t + s • u) q h z =
      simonSliceBaseTangent v θ β (a + s • simonLabelJetColumnDisplacement v θ β q u) t q h z := by
  apply Prod.ext
  · simp only [simonSliceBaseTangent, simonLabelJetColumnDisplacement, map_add, map_smul,
      add_apply, smul_apply, smul_add]
    abel
  · rfl

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
/-- Changing one column of the scaled label jet has exactly the same effect on
the area density as changing the corresponding center column by the induced
transverse vector. This identity is at fixed label and fixed other jets. -/
theorem simonSliceEuclideanJetDensity_add_labelColumn
    (A : LinkAtlas l Γ) (v : E → NormalSection Γ)
    (hk : k = l+1) (i : Fin A.count) (x : Vec l) (β : E)
    (a : Point n →L[ℝ] Vec d) (t : Point n →L[ℝ] E) (q : Vec d)
    (h : Point n →L[ℝ] Vec d) (w : Vec l →L[ℝ] Vec d)
    (j : Fin (n+1)) (u : E) (s : ℝ) :
    simonSliceEuclideanJetDensity A v hk i x β a
      (t + s • (simonBaseCoordinate n j).smulRight u) q h w =
    simonSliceEuclideanJetDensity A v hk i x β
      (a + s • (simonBaseCoordinate n j).smulRight
        (simonLabelJetColumnDisplacement v (A.param i x) β q u)) t q h w := by
  unfold simonSliceEuclideanJetDensity
  have hframe : simonSliceEuclideanJetFrame A v hk i x β a
      (t + s • (simonBaseCoordinate n j).smulRight u) q h w =
    simonSliceEuclideanJetFrame A v hk i x β
      (a + s • (simonBaseCoordinate n j).smulRight
        (simonLabelJetColumnDisplacement v (A.param i x) β q u)) t q h w := by
    funext b
    simp only [simonSliceEuclideanJetFrame, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_smul]
    rw [simonSliceBaseTangent_add_labelJetColumn]
  rw [hframe]

section Physical

variable [CompactSpace Γ] {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

/-- The intrinsic area density when the single independent scaled label-jet
column `r ∂_j B` is replaced by `r ∂_j B + s u`, with all other jets fixed. -/
def labelJetDensityPath (hk : k = l+1) (i : Fin A.count) (j : Fin (n+1))
    (p : Point n) (x : Vec l) (u : ↥(linkDegreeOneSubspace A k)) (s : ℝ) : ℝ :=
  simonSliceEuclideanJetDensity A v hk i x (P.gauge p).2
    (fderiv ℝ (fun y => (P.gauge y).1) p)
    (p.1 • fderiv ℝ (fun y => (P.gauge y).2) p + s • (simonBaseCoordinate n j).smulRight u)
    (P.dividedHeight p (A.param i x))
    (fderiv ℝ (fun y => P.height y (A.param i x)) p)
    (fderiv ℝ (fun y => P.dividedHeight p (A.param i y)) x) /
      Real.sqrt (linkChartMetric (A.param i) x).det

theorem labelJetDensityPath_eq_translationJetDensityPath
    (hk : k = l+1) (i : Fin A.count) (j : Fin (n+1))
    (p : Point n) (x : Vec l) (u : ↥(linkDegreeOneSubspace A k)) :
    P.labelJetDensityPath hk i j p x u =
      P.translationJetDensityPath hk i j p x (simonLabelJetColumnDisplacement v (A.param i x)
        (P.gauge p).2 (P.dividedHeight p (A.param i x)) u) := by
  funext s
  unfold labelJetDensityPath translationJetDensityPath
  rw [simonSliceEuclideanJetDensity_add_labelColumn]

/-- The principal flux for the scaled label jet is its actual independent
partial derivative, with the raw chart weights restored. -/
theorem hasDerivAt_labelJetDensityPath
    (hk : k = l+1) (i : Fin A.count) (j : Fin (n+1))
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v)
    {p : Point n} (hp : p ∈ Ioo 0 (τ/16) ×ˢ ball 0 τ)
    {x : Vec l} (hx : x ∈ (A.param i).source) (hb : (P.gauge p).2 ∈ U)
    (hRank : Function.Injective (fderiv ℝ (P.euclideanLinkChart hk i)
      ((simonEuclideanChartCoords n hk).symm (p,x)))) (u : ↥(linkDegreeOneSubspace A k)) :
    HasDerivAt (P.labelJetDensityPath hk i j p x u)
      (P.translationCellFlux hk (simonLabelJetColumnDisplacement v (A.param i x) (P.gauge p).2
        (P.dividedHeight p (A.param i x)) u) i j (p,x) /
        (p.1 ^ l * Real.sqrt (linkChartMetric (A.param i) x).det)) 0 := by
  rw [P.labelJetDensityPath_eq_translationJetDensityPath]
  exact P.hasDerivAt_translationJetDensityPath hk i j hU hmodel hp hx hb hRank _

end SimonPhysicalSlice

end Physical

end

end Schauder.Analyticity
