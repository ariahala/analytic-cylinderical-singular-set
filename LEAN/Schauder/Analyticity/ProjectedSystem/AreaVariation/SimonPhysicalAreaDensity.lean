import Schauder.Analyticity.Foundations.ModelCone.LinkHausdorffArea
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonChartCoordinateVolume
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPhysicalAreaCells
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonSliceEuclideanJetDensity

/-! # The mass density of a physical Simon slice relative to link volume -/

namespace Schauder.Analyticity

open MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
variable {P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q}
variable {D : AnnularChartCover A} {smallness distortion : ℝ}

namespace SimonPhysicalSlice

/-- The area density relative to the Riemannian volume of the reference link,
with the conical power of the radius removed. -/
def physicalAreaDensity (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (hk : k = l+1) (p : Point n) (θ : Γ) : ℝ :=
  relativeLinkAreaDensity A (fun i x =>
    regularChartJacobian (P.euclideanNormalizedDifferential hk i
      ((simonEuclideanChartCoords n hk).symm (p,x)))) θ

/-- On an integration cell the intrinsic density is the normalized coordinate
Jacobian divided by the Riemannian density of that chart. -/
theorem physicalAreaDensity_param (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (hk : k = l+1) (p : Point n) {i : Fin A.count} {x : Vec l} (hx : x ∈ A.integrationCell i) :
    P.physicalAreaDensity hk p (A.param i x) =
      regularChartJacobian (P.euclideanNormalizedDifferential hk i
        ((simonEuclideanChartCoords n hk).symm (p,x))) /
          Real.sqrt (linkChartMetric (A.param i) x).det :=
  relativeLinkAreaDensity_param A _ hx

set_option synthInstance.maxHeartbeats 100000 in
/-- The intrinsic density on a cell is the analytic Gram density evaluated
at the actual scaled first jets, relative to the link chart metric. -/
theorem physicalAreaDensity_param_eq_jetDensity
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (hk : k = l+1) {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v)
    {p : Point n} (hp : p ∈ Ioo 0 (τ/16) ×ˢ ball 0 τ) (hb : (P.gauge p).2 ∈ U)
    {i : Fin A.count} {x : Vec l} (hx : x ∈ A.integrationCell i) :
    P.physicalAreaDensity hk p (A.param i x) =
      simonSliceEuclideanJetDensity A v hk i x (P.gauge p).2
        (fderiv ℝ (fun y => (P.gauge y).1) p) (p.1 • fderiv ℝ (fun y => (P.gauge y).2) p)
        (P.dividedHeight p (A.param i x)) (fderiv ℝ (fun y => P.height y (A.param i x)) p)
        (fderiv ℝ (fun y => P.dividedHeight p (A.param i y)) x) /
      Real.sqrt (linkChartMetric (A.param i) x).det := by
  rw [P.physicalAreaDensity_param hk p hx]
  apply congrArg (fun c : ℝ => c / Real.sqrt (linkChartMetric (A.param i) x).det)
  let T := simonEuclideanChartCoords n hk
  let z := T.symm (p,x)
  have hT : simonEuclideanChartCoords n hk z = (p,x) := T.apply_symm_apply _
  have hz : z ∈ simonEuclideanChartSource A n τ hk i := by
    change (simonEuclideanChartCoords n hk) z ∈ (Ioo 0 (τ/16) ×ˢ ball 0 τ) ×ˢ (A.param i).source
    rw [hT]
    exact ⟨hp, hx.1⟩
  have hlabel : (P.gauge (simonEuclideanChartCoords n hk z).1).2 ∈ U := by
    rwa [hT]
  have hnorm := P.regularChartJacobian_euclideanLinkChart_eq hk i hz
  have hjet := P.regularChartJacobian_euclideanLinkChart_eq_jetDensity hk i hU hmodel hz hlabel
  dsimp only at hjet
  rw [hT] at hnorm hjet
  exact mul_left_cancel₀ (pow_ne_zero _ hp.1.1.ne') (hnorm.symm.trans hjet)

namespace EmbeddedRegularSlice

set_option synthInstance.maxHeartbeats 100000 in
/-- The mass of a whole physical patch is the base integral of its intrinsic
angular density against link volume, with the conical power of the radius. -/
theorem weight_ambientPatch_eq_lintegral_physicalAreaDensity
    (E : P.EmbeddedRegularSlice D smallness distortion)
    (hM : IsMultiplicityOneStationary (k+n) M) (hk : k = l+1) (p₀ : SimonAnnularCenter n τ)
    {B : Set (Point n)} (hB : MeasurableSet B) (hsub : B ⊆ Ioo 0 (τ/16) ×ˢ ball 0 τ) :
    weight M (P.ambientPatch B) = ∫⁻ p in B, ENNReal.ofReal (p.1 ^ l) *
      (∫⁻ θ, ENNReal.ofReal (P.physicalAreaDensity hk p θ) ∂A.riemannianVolume) := by
  let T := simonEuclideanChartCoords n hk
  let G (i : Fin A.count) (z : Point n × Vec l) :=
    ENNReal.ofReal (regularChartJacobian (fderiv ℝ (P.euclideanLinkChart hk i) (T.symm z)))
  have hG (i : Fin A.count) : Measurable (G i) :=
    ENNReal.measurable_ofReal.comp (continuous_regularChartJacobian.measurable.comp
      ((measurable_fderiv ℝ (P.euclideanLinkChart hk i)).comp T.symm.continuous.measurable))
  have hcell (i : Fin A.count) :
      (∫⁻ z in simonChartIntegrationCell A hk B i,
        ENNReal.ofReal (regularChartJacobian (fderiv ℝ (P.euclideanLinkChart hk i) z))) =
        ∫⁻ p in B, ∫⁻ x in A.integrationCell i, G i (p,x) := by
    calc
      _ = ∫⁻ z in T ⁻¹' (B ×ˢ A.integrationCell i), G i (T z) := by
        simp only [simonChartIntegrationCell, T, G, ContinuousLinearEquiv.symm_apply_apply]
      _ = ∫⁻ z in B ×ˢ A.integrationCell i, G i z :=
        (volumePreserving_simonEuclideanChartCoords n hk).setLIntegral_comp_preimage
          (hB.prod (A.measurableSet_integrationCell i)) (hG i)
      _ = _ := setLIntegral_prod _ (hG i).aemeasurable
  have hsum :
      (∑ i, ∫⁻ p in B, ∫⁻ x in A.integrationCell i, G i (p,x)) =
        ∫⁻ p in B, ∑ i, ∫⁻ x in A.integrationCell i, G i (p,x) := by
    symm
    apply lintegral_finsetSum
    intro i _
    exact (hG i).lintegral_prod_right' (ν := (volume : Measure (Vec l)).restrict (A.integrationCell i))
  rw [E.weight_ambientPatch_eq_sum hM hk p₀ hB hsub]
  simp_rw [hcell]
  rw [hsum]
  apply setLIntegral_congr_fun hB
  intro p hp
  dsimp only [physicalAreaDensity]
  rw [lintegral_relativeLinkAreaDensity, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun (A.measurableSet_integrationCell i)
  intro x hx
  have hz : T.symm (p,x) ∈ simonEuclideanChartSource A n τ hk i := by
    change T (T.symm (p,x)) ∈ (Ioo 0 (τ/16) ×ˢ ball 0 τ) ×ˢ (A.param i).source
    rw [T.apply_symm_apply]
    exact ⟨hsub hp, hx.1⟩
  have hr : 0 ≤ p.1 ^ l := pow_nonneg (hsub hp).1.1.le _
  change G i (p,x) = ENNReal.ofReal (p.1 ^ l) *
    ENNReal.ofReal (regularChartJacobian (P.euclideanNormalizedDifferential hk i (T.symm (p,x))))
  unfold G
  rw [P.regularChartJacobian_euclideanLinkChart_eq hk i hz]
  change ENNReal.ofReal ((T (T.symm (p,x))).1.1 ^ l *
    regularChartJacobian (P.euclideanNormalizedDifferential hk i (T.symm (p,x)))) = _
  rw [T.apply_symm_apply, ENNReal.ofReal_mul hr]

end EmbeddedRegularSlice

end SimonPhysicalSlice

end

end Schauder.Analyticity
