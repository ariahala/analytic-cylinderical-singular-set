import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHeightJetPath

/-! # The independent slots of the complementary angular height tests -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

set_option maxHeartbeats 900000
set_option cleanup.letToHave false

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

/-- The value/angular test increments precisely the divided height and its
angular derivative. Its base derivative slot is fixed. -/
theorem normalHeightJetDensityPath_zero_eq (hk : k = l+1) (i : Fin A.count) (u : SmoothNormalSection A)
    (p : Point n) (x : Vec l) (hr : p.1 ≠ 0) (hx : x ∈ (A.param i).source) (t : ℝ) :
    let η (y : Vec l) := (u.val (A.param i y)).val
    P.normalHeightJetDensityPath hk i u 0 p x t =
      simonSliceEuclideanJetDensity A v hk i x (P.gauge p).2
        (fderiv ℝ (fun y => (P.gauge y).1) p) (p.1 • fderiv ℝ (fun y => (P.gauge y).2) p)
        (P.dividedHeight p (A.param i x) + t • η x)
        (fderiv ℝ (fun y => P.height y (A.param i x)) p)
        (fderiv ℝ (fun y => P.dividedHeight p (A.param i y)) x + t • fderiv ℝ η x)
        / Real.sqrt (linkChartMetric (A.param i) x).det := by
  intro η
  let T := simonEuclideanChartCoords n hk
  let z := T.symm (p,x)
  let U := chartNormalHeightTest (n := n) u hk i
  let π := (ContinuousLinearMap.snd ℝ (Point n) (Vec l)).comp T.toContinuousLinearMap
  let B := T.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Point n) (Vec l))
  let S := T.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (Point n) (Vec l))
  have hT : T z = (p,x) := T.apply_symm_apply _
  have hη : DifferentiableAt ℝ η x := ((u.property i 1).contDiffAt ((A.param i).open_source.mem_nhds hx)).differentiableAt (by decide)
  have hD : fderiv ℝ U z = (fderiv ℝ η x).comp π := by
    have heq : π z = x := congrArg Prod.snd hT
    have hη' : HasFDerivAt η (fderiv ℝ η x) (π z) := by rw [heq]; exact hη.hasFDerivAt
    exact (hη'.comp z π.hasFDerivAt).fderiv
  have hbase : (fderiv ℝ U z).comp B = 0 := by
    rw [hD]
    apply ContinuousLinearMap.ext
    intro y
    change (fderiv ℝ η x) (T (T.symm (y,0))).2 = 0
    rw [T.apply_symm_apply]
    exact map_zero _
  have hang : (fderiv ℝ U z).comp S = fderiv ℝ η x := by
    rw [hD]
    apply ContinuousLinearMap.ext
    intro y
    change (fderiv ℝ η x) (T (T.symm (0,y))).2 = (fderiv ℝ η x) y
    rw [T.apply_symm_apply]
  have hu : U z = η x := congrArg η (congrArg Prod.snd hT)
  simp only [normalHeightJetDensityPath,Fin.cases_zero,normalizedHeightJetArea,
    ContinuousLinearEquiv.apply_symm_apply]
  change p.1^l * simonSliceEuclideanJetDensity A v hk i x _ _ _
    (_ + p.1⁻¹ • t • p.1 • U z) (_ + (t • p.1 • fderiv ℝ U z).comp B)
    (_ + p.1⁻¹ • (t • p.1 • fderiv ℝ U z).comp S) / _ = _
  have hB : (t • p.1 • fderiv ℝ U z).comp B = 0 := by
    rw [ContinuousLinearMap.smul_comp,ContinuousLinearMap.smul_comp,hbase]
    apply ContinuousLinearMap.ext
    intro w
    simp only [smul_apply,zero_apply,smul_zero]
  have hc : p.1⁻¹ * (t * p.1) = t := by field_simp
  have hS : p.1⁻¹ • (t • p.1 • fderiv ℝ U z).comp S = t • fderiv ℝ η x := by
    rw [ContinuousLinearMap.smul_comp,ContinuousLinearMap.smul_comp,hang]
    apply ContinuousLinearMap.ext
    intro w
    simp only [smul_apply,smul_smul,hc]
  have hv : p.1⁻¹ • t • p.1 • U z = t • η x := by rw [hu,smul_smul t,smul_smul,hc]
  rw [hB,hS,hv,add_zero]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hr)

/-- Each flux test varies only the jth undivided base-height derivative,
holding the divided height and all angular derivative slots fixed. -/
theorem normalHeightJetDensityPath_succ_eq (hk : k = l+1) (i : Fin A.count) (u : SmoothNormalSection A)
    (p : Point n) (x : Vec l) (hr : p.1 ≠ 0) (j : Fin (n+1)) (t : ℝ) :
    P.normalHeightJetDensityPath hk i u j.succ p x t =
      simonSliceEuclideanJetDensity A v hk i x (P.gauge p).2
        (fderiv ℝ (fun y => (P.gauge y).1) p) (p.1 • fderiv ℝ (fun y => (P.gauge y).2) p)
        (P.dividedHeight p (A.param i x))
        (fderiv ℝ (fun y => P.height y (A.param i x)) p + t • (simonBaseCoordinate n j).smulRight (u.val (A.param i x)).val)
        (fderiv ℝ (fun y => P.dividedHeight p (A.param i y)) x)
        / Real.sqrt (linkChartMetric (A.param i) x).det := by
  let T := simonEuclideanChartCoords n hk
  let z := T.symm (p,x)
  let π := (ContinuousLinearMap.fst ℝ (Point n) (Vec l)).comp T.toContinuousLinearMap
  let B := T.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Point n) (Vec l))
  let S := T.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (Point n) (Vec l))
  let η := (u.val (A.param i x)).val
  let G := ((simonBaseCoordinate n j).comp π).smulRight η
  have hb : G.comp B = (simonBaseCoordinate n j).smulRight η := by
    apply ContinuousLinearMap.ext
    intro y
    change simonBaseCoordinate n j (T (T.symm (y,0))).1 • η = simonBaseCoordinate n j y • η
    rw [T.apply_symm_apply]
  have ha : G.comp S = 0 := by
    apply ContinuousLinearMap.ext
    intro y
    change simonBaseCoordinate n j (T (T.symm (0,y))).1 • η = 0
    rw [T.apply_symm_apply]
    simp
  have hT : T z = (p,x) := T.apply_symm_apply _
  have hu : chartNormalHeightTest u hk i z = η :=
    congrArg (fun y => (u.val (A.param i y)).val) (congrArg Prod.snd hT)
  simp only [normalHeightJetDensityPath,Fin.cases_succ,normalizedHeightJetArea,
    ContinuousLinearEquiv.apply_symm_apply,smul_zero,add_zero]
  change _ * simonSliceEuclideanJetDensity A v hk i x _ _ _ _
    (_ + (t • ((simonBaseCoordinate n j).comp π).smulRight (chartNormalHeightTest u hk i z)).comp B)
    (_ + p.1⁻¹ • (t • ((simonBaseCoordinate n j).comp π).smulRight (chartNormalHeightTest u hk i z)).comp S) / _ = _
  rw [hu]
  change _ * simonSliceEuclideanJetDensity _ _ _ _ _ _ _ _ _ (_ + (t • G).comp B) (_ + _ • (t • G).comp S) /
    (_ * _) = _
  have ha' : p.1⁻¹ • (t • G).comp S = 0 := by
    rw [ContinuousLinearMap.smul_comp,ha]
    apply ContinuousLinearMap.ext
    intro w
    simp only [smul_apply,zero_apply,smul_zero]
  rw [ha',ContinuousLinearMap.smul_comp,hb,add_zero]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hr)

end SimonPhysicalSlice
end Schauder.Analyticity
