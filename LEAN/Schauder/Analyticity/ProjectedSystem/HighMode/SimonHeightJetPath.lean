import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHeightNormalizedJetArea
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHeightAngularTest

/-! # Independent height-jet derivatives on normal angular tests -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

private theorem hasDerivAt_transportedHeightJetArea_ray {N D m : ℕ} (f : Vec N → Vec D)
    (T : Vec N → Vec m →L[ℝ] Vec D) (x : Vec N) (hi : Function.Injective (fderiv ℝ f x))
    (a : Vec m) (G : Vec N →L[ℝ] Vec m) :
    HasDerivAt (fun t : ℝ => transportedHeightJetArea f T x (t • a) (t • G))
      (fderiv ℝ regularChartJacobian (fderiv ℝ f x) ((fderiv ℝ T x).flip a + (T x).comp G)) 0 := by
  let L := fderiv ℝ f x
  let H := (fderiv ℝ T x).flip a + (T x).comp G
  have ht : HasDerivAt (fun t : ℝ => L + t • H) H 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const H).const_add L
  have heq : (fun t : ℝ => transportedHeightJetArea f T x (t • a) (t • G)) =
      fun t : ℝ => regularChartJacobian (L+t • H) := by
    funext t
    simp only [transportedHeightJetArea,map_smul,ContinuousLinearMap.comp_smul,L,H,smul_add]
  rw [heq]
  exact (analyticAt_regularChartJacobian hi).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (by ext v : 1; simp [L,smul_apply])

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

/-- The normalized independent height-jet path at a single point. For the
source entry, only divided height and its angular derivative vary. For a
flux entry, only one undivided base derivative varies. The quotient gives
the density relative to link Riemannian volume. -/
noncomputable def normalHeightJetDensityPath (hk : k = l+1) (i : Fin A.count) (u : SmoothNormalSection A)
    (a : Fin ((n+1)+1)) (p : Point n) (x : Vec l) (t : ℝ) : ℝ :=
  let T := simonEuclideanChartCoords n hk
  let π := (ContinuousLinearMap.fst ℝ (Point n) (Vec l)).comp T.toContinuousLinearMap
  let z := T.symm (p,x)
  let U := chartNormalHeightTest (n := n) u hk i
  let r := p.1
  let e := P.normalizedHeightJetArea hk i z
  Fin.cases (e (t • (r • U z)) (t • (r • fderiv ℝ U z)))
    (fun j => e 0 (t • (((simonBaseCoordinate n j).comp π).smulRight (U z)))) a /
    (r^l * Real.sqrt (linkChartMetric (A.param i) x).det)

set_option maxHeartbeats 800000 in
set_option cleanup.letToHave false in
/-- Each independent height-jet derivative equals the associated source
or flux coefficient, with its radial power and chart volume restored. -/
theorem hasDerivAt_normalHeightJetDensityPath (hk : k = l+1) (i : Fin A.count) (u : SmoothNormalSection A)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U) (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v)
    {p : Point n} (hp : p ∈ Ioo 0 (τ/16) ×ˢ ball 0 τ) {x : Vec l} (hx : x ∈ (A.param i).source)
    (hb : (P.gauge p).2 ∈ U)
    (hi : Function.Injective (fderiv ℝ (P.euclideanLinkChart hk i) ((simonEuclideanChartCoords n hk).symm (p,x))))
    (a : Fin ((n+1)+1)) :
    HasDerivAt (P.normalHeightJetDensityPath hk i u a p x)
      (Fin.cases (p.1 * P.shapeCoefficient hk (P.normalHeightShape u) i 0 (p,x))
        (fun j => P.shapeCoefficient hk (P.normalHeightShape u) i j.succ (p,x)) a /
        (p.1^l * Real.sqrt (linkChartMetric (A.param i) x).det)) 0 := by
  let T := simonEuclideanChartCoords n hk
  let z := T.symm (p,x)
  let Φ := P.heightTransportChart hk i
  let f := P.euclideanLinkChart hk i
  let U₀ := chartNormalHeightTest (n := n) u hk i
  let e := transportedHeightJetArea f Φ z
  let den := p.1^l * Real.sqrt (linkChartMetric (A.param i) x).det
  have hz' : simonEuclideanChartCoords n hk z = (p,x) := T.apply_symm_apply _
  have hz : z ∈ simonEuclideanChartSource A n τ hk i := by
    change simonEuclideanChartCoords n hk z ∈ (Ioo 0 (τ/16) ×ˢ ball (0 : Vec n) τ) ×ˢ (A.param i).source
    rw [hz']
    exact ⟨hp,hx⟩
  have hβ : (P.gauge (simonEuclideanChartCoords n hk z).1).2 ∈ U := by rwa [hz']
  have he (a G) : P.normalizedHeightJetArea hk i z a G = e a G :=
    (P.transportedHeightJetArea_eq_normalized hk i hU hmodel hz hβ a G).symm
  have hT := (P.contDiffAt_heightTransportChart hk i hU hmodel hz hβ).differentiableAt (by simp)
  cases a using Fin.cases with
  | zero =>
    have hc := P.shapeCoefficient_normalHeight_zero u hk i hz hi hT
    dsimp only at hc
    rw [hz',fderiv_transportedHeightJetArea_value _ _ hi,fderiv_transportedHeightJetArea_gradient _ _ hi] at hc
    have h := hasDerivAt_transportedHeightJetArea_ray f Φ z hi (p.1 • U₀ z) (p.1 • fderiv ℝ U₀ z)
    change HasDerivAt (fun t : ℝ => P.normalizedHeightJetArea hk i z (t • (p.1 • U₀ z)) (t • (p.1 • fderiv ℝ U₀ z)) / den) _ 0
    simp_rw [he]
    apply (h.div_const den).congr_deriv
    simp only [Fin.cases_zero,hc,map_smul,ContinuousLinearMap.comp_smul,map_add,smul_eq_mul,mul_add,f,Φ,U₀,den]
    rfl
  | succ j =>
    let π := (ContinuousLinearMap.fst ℝ (Point n) (Vec l)).comp T.toContinuousLinearMap
    let G := ((simonBaseCoordinate n j).comp π).smulRight (U₀ z)
    have hc := P.shapeCoefficient_normalHeight_succ u hk i hi j
    dsimp only at hc
    rw [hz',fderiv_transportedHeightJetArea_gradient _ _ hi] at hc
    have h := hasDerivAt_transportedHeightJetArea_ray f Φ z hi 0 G
    change HasDerivAt (fun t : ℝ => P.normalizedHeightJetArea hk i z 0 (t • G) / den) _ 0
    simp_rw [he]
    simpa only [smul_zero,map_zero,zero_add,Fin.cases_succ,hc,den,f,Φ,G,U₀,T,π] using h.div_const den

end SimonPhysicalSlice
end Schauder.Analyticity
