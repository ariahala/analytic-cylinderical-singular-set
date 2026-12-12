import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiJetSlots
import Schauder.Analyticity.ProjectedSystem.Translation.SimonIntrinsicTranslationEquation
import Schauder.Analyticity.ProjectedSystem.DegreeOne.SimonIntrinsicDegreeOneEquation
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonIntrinsicHighHeightEquation
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHeightPureJetSlots

/-! # The physical mode paths as restrictions of the same area covector -/

namespace Schauder.Analyticity
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option cleanup.letToHave false
set_option maxHeartbeats 1200000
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

/-- The angular chart coefficients used in the three named stationary balances
are partial derivatives of one unrestricted physical area density. The
degree-one gradient is already scaled here, and the normalized height source
uses the height value and angular derivative together. -/
theorem physicalModePaths_eq_same_covector
    (E : P.EmbeddedRegularSlice D smallness distortion) (hk : k = l+1)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (p : SimonAnnularCenter n τ)
    (hb : (P.gauge p.val).2 ∈ U) (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source)
    (w : Vec d) (u : linkDegreeOneSubspace A k) (η : SmoothNormalSection A) (j : Fin (n+1)) :
    let J := simonPhysicalFieldJet A (fun y => (P.gauge y).1) (fun y => (P.gauge y).2) P.height p.val i x
    let Q := fderiv ℝ (simonAreaFirstJetDensity (n := n) A v hk i x) J
    let V (x : Vec l) := (η.val (A.param i x)).val
    let L := simonBaseCoordinate n j
    deriv (P.translationJetDensityPath hk i j p.val x w) 0 = Q (0,L.smulRight w,0,0,0,0) ∧
    deriv (P.labelJetDensityPath hk i j p.val x u) 0 = Q (0,0,L.smulRight u,0,0,0) ∧
    deriv (P.degreeOneValueJetDensityPath hk i p.val x u) 0 = Q (u,0,0,0,0,0) ∧
    deriv (P.normalHeightJetDensityPath hk i η 0 p.val x) 0 = Q (0,0,0,V x,0,fderiv ℝ V x) ∧
    deriv (P.normalHeightJetDensityPath hk i η j.succ p.val x) 0 = Q (0,0,0,0,L.smulRight (V x),0) := by
  intro J Q V L
  let Z := SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l
  let F := simonAreaFirstJetDensity (n := n) A v hk i x
  let B := (P.gauge p.val).2
  let Da := fderiv ℝ (fun y => (P.gauge y).1) p.val
  let Db := p.val.1 • fderiv ℝ (fun y => (P.gauge y).2) p.val
  let H := P.dividedHeight p.val (A.param i x)
  let DH := fderiv ℝ (fun y => P.height y (A.param i x)) p.val
  let A₁ := fderiv ℝ (fun y => P.dividedHeight p.val (A.param i y)) x
  let T := simonEuclideanChartCoords n hk
  let z := T.symm (p.val,x)
  have hz : z ∈ simonEuclideanChartSource A n τ hk i := by
    change T z ∈ _ ×ˢ _
    rw [T.apply_symm_apply]
    exact ⟨p.property,hx⟩
  have hz' : T z = (p.val,x) := T.apply_symm_apply _
  let O := ⋃ c : SimonAnnularCenter n τ, physicalAnnularBaseBall c.val
  have hO := isOpen_iUnion_physicalAnnularBaseBall (fun c : SimonAnnularCenter n τ => c.val)
  have hat : (p.val,x) ∈ O ×ˢ (A.param i).source := ⟨simonBase_subset_iUnion_physicalAnnularBaseBall τ p.property,hx⟩
  have hH := ((P.height_chart_smooth i).contDiffAt ((hO.prod (A.param i).open_source).mem_nhds hat)).differentiableAt (by simp)
  have hHx := hH.comp x (f := fun y => (p.val,y)) ((differentiableAt_const _).prodMk differentiableAt_id)
  have hang : A₁ = p.val.1⁻¹ • fderiv ℝ (fun y => P.height p.val (A.param i y)) x :=
    (hHx.hasFDerivAt.const_smul _).fderiv
  have hJ : J = (B,Da,Db,H,DH,A₁) := by rw [hang]; rfl
  have hb' : (P.gauge (T z).1).2 ∈ U := by rwa [hz']
  have hj := P.regularChartJacobian_euclideanLinkChart_eq_jetDensity hk i hU hg hz hb'
  dsimp only at hj
  rw [show simonEuclideanChartCoords n hk z = (p.val,x) from hz'] at hj
  have hpos := regularChartJacobian_pos _ (P.euclideanLinkChart_smooth_fullRank hk i (E.smooth_immersion i) hz).2
  rw [hj] at hpos
  have hfpos : 0 < F J := by
    rw [hJ]
    exact div_pos (pos_of_mul_pos_right hpos (pow_nonneg p.property.1.1.le _)) (Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos)
  have hd : DifferentiableAt ℝ F J := (hg.contDiffAt_simonAreaFirstJetDensity_of_pos hU hk i hx J hb hfpos).differentiableAt (by simp)
  have ray (f : ℝ → ℝ) (dB : linkDegreeOneSubspace A k) (dA : Point n →L[ℝ] Vec d)
      (dT : Point n →L[ℝ] linkDegreeOneSubspace A k) (dH : Vec d) (dP : Point n →L[ℝ] Vec d)
      (dX : Vec l →L[ℝ] Vec d)
      (he : ∀ t, f t = simonSliceEuclideanJetDensity A v hk i x (B+t • dB) (Da+t • dA)
        (Db+t • dT) (H+t • dH) (DH+t • dP) (A₁+t • dX) / Real.sqrt (linkChartMetric (A.param i) x).det) :
      deriv f 0 = Q (dB,dA,dT,dH,dP,dX) := by
    have hh : f = fun t : ℝ => F (J+t • (dB,dA,dT,dH,dP,dX)) := by
      funext t
      rw [hJ]
      exact he t
    exact (congrArg (fun g : ℝ → ℝ => deriv g 0) hh).trans
      (hasDerivAt_areaJet_ray (X := Z) (F := F) (J := J) hd (dB,dA,dT,dH,dP,dX)).deriv
  have zeroMap {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (t : ℝ) :
      t • (0 : X →L[ℝ] Y) = 0 := by
    apply ContinuousLinearMap.ext
    intro y
    change t • (0 : Y) = 0
    exact smul_zero t
  refine ⟨ray _ 0 (L.smulRight w) 0 0 0 0 ?_,ray _ 0 0 (L.smulRight u) 0 0 0 ?_,
    ray _ u 0 0 0 0 0 ?_,ray _ 0 0 0 (V x) 0 (fderiv ℝ V x) ?_,ray _ 0 0 0 0 (L.smulRight (V x)) 0 ?_⟩
  · intro t
    simp only [zeroMap,smul_zero,add_zero]
    rfl
  · intro t
    simp only [zeroMap,smul_zero,add_zero]
    rfl
  · intro t
    simp only [zeroMap,smul_zero,add_zero]
    rfl
  · intro t
    rw [P.normalHeightJetDensityPath_zero_eq hk i η p.val x p.property.1.1.ne' hx t]
    simp only [zeroMap,smul_zero,add_zero]
    rfl
  · intro t
    rw [P.normalHeightJetDensityPath_succ_eq hk i η p.val x p.property.1.1.ne' j t]
    simp only [zeroMap,smul_zero,add_zero]
    rfl

end SimonPhysicalSlice.EmbeddedRegularSlice
end
end Schauder.Analyticity
