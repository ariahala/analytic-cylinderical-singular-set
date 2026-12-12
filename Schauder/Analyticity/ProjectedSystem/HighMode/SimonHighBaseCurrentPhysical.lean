import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighEulerOverlap
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighEulerTrialCoefficients
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceChart
import Schauder.Analyticity.ProjectedSystem.AreaVariation.RadialPowerDivergence

/-! # Physical identification of the high base current -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

open private heightFluxCLM heightFluxCLM_eval contDiffAt_integralBaseCLM
  from Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighEulerTrialCoefficients
open private contDiffOn_chartDensity
  from Schauder.Geometry.Link.Spectral.LinkJacobiResolventChartCoefficients

/-- The high base current in the independent normal-connection variables,
before the radial power and chart volume density are restored. -/
def simonCovariantHeightBaseCurrent (A : LinkAtlas l Γ)
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k = l + 1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (j : Fin (n + 1)) (i : Fin A.count) (p : Point n) (x : Vec l) (w : Vec d) : ℝ :=
  fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk i x)
    (simonTranslationCovariantTrialJet A a b H p i x)
    (simonAreaBaseHeightGradientSlot ((simonBaseCoordinate n j).smulRight w))

set_option maxHeartbeats 1000000 in
private theorem simonHeightBaseCovector_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → NormalSection Γ) (hk : k = l + 1) (i : Fin A.count) (x : Vec l)
    (z : SimonAreaFirstJet E n d l) (W : Point n →L[ℝ] Vec d) :
    fderiv ℝ (simonAreaFirstJetDensity A v hk i x) (simonTranslationChartShear A i x z) (0,0,0,0,W,0) =
      fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk i x) z (0,0,0,0,W,0) := by
  let T := simonTranslationChartShear (E := E) (n := n) A i x
  let I : SimonAreaFirstJet E n d l := (0,0,0,0,W,0)
  have h : T I = I := by simp [I, T, simonTranslationChartShear, simonTranslationJetShear]
  change _ = fderiv ℝ (simonAreaFirstJetDensity A v hk i x ∘ T) z I
  rw [T.comp_right_fderiv, ContinuousLinearMap.comp_apply]
  exact congrArg (fderiv ℝ (simonAreaFirstJetDensity A v hk i x) (T z)) h.symm

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option backward.isDefEq.respectTransparency false in
/-- The shear from covariant to raw jet coordinates fixes an isolated base
height column. Thus either jet convention gives the same scalar current. -/
theorem simonCovariantHeightBaseCurrent_eq_raw (A : LinkAtlas l Γ)
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k = l + 1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (j : Fin (n + 1)) (i : Fin A.count) (p : Point n) (x : Vec l) (w : Vec d) :
    simonCovariantHeightBaseCurrent A v hk a b H j i p x w =
      fderiv ℝ (simonAreaFirstJetDensity A v hk i x) (simonPhysicalFieldJet A a b H p i x)
        (simonAreaBaseHeightGradientSlot ((simonBaseCoordinate n j).smulRight w)) := by
  let T := simonTranslationChartShear (E := ↥(linkDegreeOneSubspace A k)) (n := n) A i x
  let z := simonTranslationCovariantTrialJet A a b H p i x
  let W := (simonBaseCoordinate n j).smulRight w
  have he : T z = simonPhysicalFieldJet A a b H p i x := T.apply_symm_apply _
  change fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk i x) z (0,0,0,0,W,0) = _
  rw [← simonHeightBaseCovector_chart v hk i x z W, he]
  rfl

/-- The successor coefficient of the physical height test is the covariant
base current multiplied by the radial and chart volume factors. -/
theorem simonPhysicalAmplitudeChartCoefficient_height_succ_eq (A : LinkAtlas l Γ)
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k = l + 1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (η : C(Γ, Vec d)) (j : Fin (n + 1)) (i : Fin A.count) (p : Point n) (x : Vec l) :
    simonPhysicalAmplitudeChartCoefficient A v hk a b H 0 0 η j.succ i p x =
      p.1 ^ (k - 1) * (Real.sqrt (linkChartMetric (A.param i) x).det *
        simonCovariantHeightBaseCurrent A v hk a b H j i p x (η (A.param i x))) := by
  rw [simonCovariantHeightBaseCurrent_eq_raw]
  simp only [simonPhysicalAmplitudeChartCoefficient, Fin.cases_succ, simonAmplitudeGradientJet,
    ContinuousLinearMap.smulRight_zero, smul_zero, ← mul_assoc]
  rfl

/-- On a smooth height test, multiplying the physical chart base divergence
by the radius yields the normalized covariant divergence with the chart volume. -/
theorem radial_mul_simonPhysicalAmplitudeChartHeightBaseDivergence (A : LinkAtlas l Γ)
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k = l + 1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (η : C(Γ, Vec d)) (i : Fin A.count) (p : Point n) (x : Vec l)
    (hC : ∀ j, DifferentiableAt ℝ
      (fun q => simonCovariantHeightBaseCurrent A v hk a b H j i q x (η (A.param i x))) p) :
    let C j q := simonCovariantHeightBaseCurrent A v hk a b H j i q x (η (A.param i x))
    p.1 * (∑ j : Fin (n + 1), dirDeriv (coordDir n j)
      (fun q => simonPhysicalAmplitudeChartCoefficient A v hk a b H 0 0 η j.succ i q x) p) =
    p.1 ^ (k - 1) * (Real.sqrt (linkChartMetric (A.param i) x).det *
      ((((k - 1 : ℕ) : ℝ) * C 0 p) + p.1 * ∑ j : Fin (n + 1), dirDeriv (coordDir n j) (C j) p)) := by
  intro C
  let μ := Real.sqrt (linkChartMetric (A.param i) x).det
  let G (j : Fin (n + 1)) (q : Point n) := μ * C j q
  have hG (j : Fin (n + 1)) : DifferentiableAt ℝ (G j) p := (hC j).const_mul μ
  have hd (j : Fin (n + 1)) : dirDeriv (coordDir n j) (G j) p = μ * dirDeriv (coordDir n j) (C j) p := by
    change (fderiv ℝ (fun q => μ * C j q) p) (coordDir n j) = _
    rw [((hC j).hasFDerivAt.const_mul μ).fderiv]
    rfl
  simp_rw [simonPhysicalAmplitudeChartCoefficient_height_succ_eq]
  change p.1 * (∑ j, dirDeriv (coordDir n j) (fun q => q.1 ^ (k - 1) * G j q) p) = _
  rw [radial_mul_divergence_pow (k - 1) G p hG]
  simp_rw [hd, ← Finset.mul_sum]
  dsimp only [G]
  ring

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 3500 in
set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- For a smooth trial, the normalized physical height base divergence is
the sum of the corresponding covariant expressions on the disjoint cells.
Only the first base derivatives of the currents carry a radius factor. -/
theorem HasSimonGaugeModelGeometry.highEulerBaseDivergence_eq_sum_cells
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (hk : k = l + 1)
    (hk₂ : 2 ≤ k) (D : AnnularChartCover A)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (p : Point n) (hp : 0 < p.1) (hbU : b p ∈ U) (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p)
    (hH : ∀ i x, x ∈ closedBall (D.center i) (D.radius i) →
      ContDiffAt ℝ ∞ (fun z : Point n × Vec l => H z.1 (A.param (D.index i) z.2)) (p, x))
    (hpos : ∀ i x, x ∈ closedBall (D.center i) (D.radius i) →
      0 < simonAreaFirstJetDensity A v hk (D.index i) x
        (simonPhysicalFieldJet A a b H p (D.index i) x))
    (u : SmoothNormalSection A) :
    let C (j : Fin (n + 1)) (i : Fin D.count) (x : Vec l) (q : Point n) :=
      simonCovariantHeightBaseCurrent A v hk a b H j (D.index i) q x ((u.val (A.param (D.index i) x)).val)
    (∑ j : Fin (n + 1), dirDeriv (coordDir n j) (simonPhysicalAmplitudeCoefficient A D v hk a b H
      0 0 (simonJacobiFixedField A u) j.succ) p) / p.1 ^ (k - 2) =
      ∑ i, ∫ x in simonPrecompactAngularCell D i,
        Real.sqrt (linkChartMetric (A.param (D.index i)) x).det *
          ((((k - 1 : ℕ) : ℝ) * C 0 i x p) + p.1 * ∑ j : Fin (n + 1), dirDeriv (coordDir n j) (C j i x) p) := by
  intro C
  let P := Point n × Vec l
  let Q (i : Fin D.count) (z : P) : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l →L[ℝ] ℝ :=
    fderiv ℝ (simonAreaFirstJetDensity A v hk (D.index i) z.2)
      (simonPhysicalFieldJet A a b H z.1 (D.index i) z.2)
  let F (j : Fin (n + 1)) (i : Fin D.count) (z : P) := heightFluxCLM A v hk a b H j (D.index i) z.1 z.2
  let J (i : Fin D.count) := simonPrecompactAngularCell D i
  let η (i : Fin D.count) (x : Vec l) := (u.val (A.param (D.index i) x)).val
  let I (j : Fin (n + 1)) (i : Fin D.count) (x : Vec l) :=
    fderiv ℝ (F j i) (p,x) (coordDir n j,0) (η i x)
  have hQ i x (hx : x ∈ closedBall (D.center i) (D.radius i)) : ContDiffAt ℝ ∞ (Q i) (p,x) :=
    hg.contDiffAt_simonPhysicalCovector_of_smooth hU hk a b H p (D.index i) hp
      (closedBall_subset_simonAngularSource D i hx) hbU ha hb (hH i x hx) (hpos i x hx)
  have hη i x (hx : x ∈ closedBall (D.center i) (D.radius i)) : ContDiffAt ℝ ∞ (η i) x :=
    (contDiffOn_infty.mpr (u.property (D.index i))).contDiffAt
      ((A.param (D.index i)).open_source.mem_nhds (closedBall_subset_simonAngularSource D i hx))
  have hF j i x (hx : x ∈ closedBall (D.center i) (D.radius i)) : ContDiffAt ℝ ∞ (F j i) (p,x) := by
    let slot : Vec d →L[ℝ] SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l :=
      simonAreaBaseHeightGradientSlot.toContinuousLinearMap.comp
      (ContinuousLinearMap.smulRightL ℝ (Point n) (Vec d) (simonBaseCoordinate n j))
    have hr : ContDiffAt ℝ ∞ (fun z : P => z.1.1) (p,x) := contDiffAt_fst.fst
    have hm := (((contDiffOn_chartDensity A (D.index i)).contDiffAt
      ((A.param (D.index i)).open_source.mem_nhds (closedBall_subset_simonAngularSource D i hx))).comp
        (p,x) (f := fun z : P => z.2) contDiffAt_snd)
    exact ((hr.pow _).mul hm).smul ((hQ i x hx).clm_comp (contDiffAt_const (c := slot)))
  have hC j i x (hx : x ∈ closedBall (D.center i) (D.radius i)) : DifferentiableAt ℝ (C j i x) p := by
    let T : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l :=
      simonAreaBaseHeightGradientSlot ((simonBaseCoordinate n j).smulRight (η i x))
    have he : C j i x = fun q => Q i (q,x) T := by
      funext q
      exact simonCovariantHeightBaseCurrent_eq_raw A v hk a b H j (D.index i) q x (η i x)
    rw [he]
    exact ((((hQ i x hx).comp p (contDiffAt_id.prodMk contDiffAt_const)).clm_apply
      contDiffAt_const).differentiableAt (by simp))
  have hi j i : IntegrableOn (I j i) (J i) := by
    have hcont : ContinuousOn (I j i) (closedBall (D.center i) (D.radius i)) := by
      intro x hx
      have hinc : ContinuousAt (fun y : Vec l => (p,y)) x := continuousAt_const.prodMk continuousAt_id
      exact (((((hF j i x hx).continuousAt_fderiv (by simp)).comp hinc).clm_apply
        continuousAt_const).clm_apply (hη i x hx).continuousAt).continuousWithinAt
    exact (hcont.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      (simonPrecompactAngularCell_subset_closedBall D i)
  have hd j : dirDeriv (coordDir n j) (simonPhysicalAmplitudeCoefficient A D v hk a b H
      0 0 (simonJacobiFixedField A u) j.succ) p = ∑ i, ∫ x in J i, I j i x := by
    have he : simonPhysicalAmplitudeCoefficient A D v hk a b H 0 0
        (simonJacobiFixedField A u) j.succ = fun q => ∑ i, ∫ x in J i, F j i (q,x) (η i x) := by
      funext q
      simp only [simonPhysicalAmplitudeCoefficient, heightFluxCLM_eval]
      rfl
    have hcell := fun i => contDiffAt_integralBaseCLM D i (F j i) (η i) p
      (coordDir n j) (hF j i) (hη i)
    rw [he, dirDeriv, fderiv_fun_sum (fun i _ => (hcell i).1), sum_apply]
    exact Finset.sum_congr rfl fun i _ => (hcell i).2
  have hxD j i x (hx : x ∈ closedBall (D.center i) (D.radius i)) :
      dirDeriv (coordDir n j) (fun q => simonPhysicalAmplitudeChartCoefficient A v hk a b H 0 0
        (simonJacobiFixedField A u) j.succ (D.index i) q x) p = I j i x := by
    simp_rw [heightFluxCLM_eval]
    let L : (Vec d →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (η i x)
    have hp' : HasFDerivAt (fun q : Point n => (q,x)) (ContinuousLinearMap.inl ℝ (Point n) (Vec l)) p :=
      hasFDerivAt_prodMk_left p x
    have h := L.hasFDerivAt.comp p (((hF j i x hx).differentiableAt (by simp)).hasFDerivAt.comp p hp')
    exact congrArg (fun T : Point n →L[ℝ] ℝ => T (coordDir n j)) h.fderiv
  have hscale : p.1 ^ (k - 1) = p.1 * p.1 ^ (k - 2) := by
    rw [← pow_succ']
    congr 1
    omega
  have hp0 : p.1 ≠ 0 := hp.ne'
  apply (div_eq_iff (pow_ne_zero _ hp0)).2
  apply mul_left_cancel₀ hp0
  simp_rw [hd]
  rw [Finset.sum_comm, Finset.mul_sum, mul_left_comm p.1, ← hscale, mul_comm _ (p.1 ^ (k - 1)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_finsetSum _ (fun j _ => hi j i), ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_simonPrecompactAngularCell D i) fun x hx => ?_
  have hx' := simonPrecompactAngularCell_subset_closedBall D i hx
  have hrow := radial_mul_simonPhysicalAmplitudeChartHeightBaseDivergence A v hk a b H
    (simonJacobiFixedField A u) (D.index i) p x (fun j => hC j i x hx')
  simp_rw [hxD _ i x hx'] at hrow
  exact hrow

end
end Schauder.Analyticity
