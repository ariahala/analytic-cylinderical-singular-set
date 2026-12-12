import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiNamedSlots

namespace Schauder.Analyticity
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option cleanup.letToHave false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 90000

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {chart : NormalizedLinkChart A k} {hs : ∀ θ : Γ, ‖θ.val‖ = 1}
  {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
  {v : linkDegreeOneSubspace A k → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
  {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
  {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
  {P : SimonPhysicalSlice chart hs M Φ b v bounds σ τ ε R C Cs q}
  {D : AnnularChartCover A} {smallness distortion : ℝ}

namespace SimonPhysicalSlice.EmbeddedRegularSlice

open private existsUnique_integrationCell from Schauder.Analyticity.Foundations.ModelCone.LinkHausdorffArea
open private momentCoverAtlas from Schauder.Analyticity.Deduction.TangentCylinderRecovery.LinkPolynomialAreaMoments

/-- The named translation, label, and complementary-height coefficients are the
intrinsic angular integrals of their individual partial covectors. -/
theorem intrinsicModeCoefficients_eq_integrated_covector
    (E : P.EmbeddedRegularSlice D smallness distortion) (hk : k = l+1)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (p : SimonAnnularCenter n τ)
    (hb : (P.gauge p.val).2 ∈ U) (w : Vec d) (u : linkDegreeOneSubspace A k)
    (η : SmoothNormalSection A) (j : Fin (n+1)) :
    let J := fun i x => simonPhysicalFieldJet A (fun y => (P.gauge y).1) (fun y => (P.gauge y).2) P.height p.val i x
    let Q := fun i x => fderiv ℝ (simonAreaFirstJetDensity (n := n) A v hk i x) (J i x)
    let I := fun T : Fin A.count → Vec l → SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l =>
      ∫ θ, simonPrecompactAngularFunction D (fun a x => Q (D.index a) x (T (D.index a) x)) θ ∂A.riemannianVolume
    let V := fun (i : Fin A.count) (x : Vec l) => (η.val (A.param i x)).val
    let L := simonBaseCoordinate n j
    P.intrinsicTranslationCurrent D hk w j p.val = I (fun _ _ => (0,L.smulRight w,0,0,0,0)) ∧
    P.intrinsicDegreeOneCurrent D hk u j p.val = I (fun _ _ => (0,0,L.smulRight u,0,0,0)) ∧
    P.intrinsicDegreeOneSource D hk u p.val = I (fun _ _ => (u,0,0,0,0,0)) ∧
    P.intrinsicNormalHeightCoefficient D hk η 0 p.val = I (fun i x => (0,0,0,V i x,0,fderiv ℝ (V i) x)) ∧
    P.intrinsicNormalHeightCoefficient D hk η j.succ p.val = I (fun i x => (0,0,0,0,L.smulRight (V i x),0)) := by
  intro J Q I V L
  let Z := SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l
  have lift (g : Fin A.count → Vec l → ℝ) (T : Fin A.count → Vec l → Z)
      (h : ∀ i x, x ∈ (A.param i).source → g i x = Q i x (T i x)) :
      (∫ θ, simonPrecompactAngularFunction D (fun a => g (D.index a)) θ ∂A.riemannianVolume) = I T := by
    apply integral_congr_ae
    filter_upwards with θ
    obtain ⟨a,x,hx,he⟩ := (existsUnique_integrationCell (momentCoverAtlas D) θ).exists
    have hv : A.param (D.index a) x = θ := he
    rw [← hv,simonPrecompactAngularFunction_param D _ hx,simonPrecompactAngularFunction_param D _ hx]
    exact h _ x (closedBall_subset_simonAngularSource D a (simonPrecompactAngularCell_subset_closedBall D a hx))
  have h {i : Fin A.count} {x : Vec l} (hx : x ∈ (A.param i).source) :=
    E.physicalModePaths_eq_same_covector hk hU hg p hb i hx w u η j
  exact ⟨lift (fun i x => deriv (P.translationJetDensityPath hk i j p.val x w) 0) (fun _ _ => (0,L.smulRight w,0,0,0,0)) (fun _ _ hx => (h hx).1),
    lift (fun i x => deriv (P.labelJetDensityPath hk i j p.val x u) 0) (fun _ _ => (0,0,L.smulRight u,0,0,0)) (fun _ _ hx => (h hx).2.1),
    lift (fun i x => deriv (P.degreeOneValueJetDensityPath hk i p.val x u) 0) (fun _ _ => (u,0,0,0,0,0)) (fun _ _ hx => (h hx).2.2.1),
    lift (fun i x => deriv (P.normalHeightJetDensityPath hk i η 0 p.val x) 0) (fun i x => (0,0,0,V i x,0,fderiv ℝ (V i) x)) (fun _ _ hx => (h hx).2.2.2.1),
    lift (fun i x => deriv (P.normalHeightJetDensityPath hk i η j.succ p.val x) 0) (fun i x => (0,0,0,0,L.smulRight (V i x),0)) (fun _ _ hx => (h hx).2.2.2.2)⟩

end SimonPhysicalSlice.EmbeddedRegularSlice
end
end Schauder.Analyticity
