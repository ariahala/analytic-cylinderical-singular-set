import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonCompactAreaDominationModel
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalBalanceJacobi
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalBalanceJacobiCells
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonCompactAreaTransition
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonCompactAreaDomination

/-! # The derivative of the weak physical balance on a finite chart cover -/

namespace Schauder.Analyticity
set_option cleanup.letToHave false
set_option maxHeartbeats 1200000
open Filter MeasureTheory Metric Set
open scoped ContDiff Topology
noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

open private contDiffAt_partialTime from Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonCompactAreaDomination

private theorem displacedHessian_chart_data (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (Y : ℝ → Point n → Γ → Vec d) (hzero : ∀ p θ, Y 0 p θ = 0)
    {K : Set (Point n)} (hp : ∀ p ∈ K, 0 < p.1)
    (hY : ∀ i : Fin A.count, ∀ p ∈ K, ∀ x ∈ (A.param i).source,
      ContDiffAt ℝ 3 (fun z : ℝ × Point n × Vec l => Y z.1 z.2.1 (A.param i z.2.2)) (0,p,x)) :
    (∀ i : Fin A.count, ContinuousOn (fun z : Point n × Vec l =>
      simonModelDisplacedAreaHessian A Y z.1 i z.2) (K ×ˢ (A.param i).source)) ∧
    ∀ p ∈ K, ∀ i j x y, x ∈ (A.param i).source → y ∈ (A.param j).source →
      A.param i x = A.param j y →
      simonModelDisplacedAreaHessian A Y p i x = simonModelDisplacedAreaHessian A Y p j y := by
  constructor
  · rintro i ⟨p,x⟩ ⟨hpK,hx⟩
    let F (t : ℝ) (z : Point n × Vec l) := simonModelDisplacedAreaDensity A Y z.1 i z.2 t
    have hf : ContDiffAt ℝ 2 F.uncurry (0,p,x) :=
      contDiffAt_simonModelDisplacedAreaDensity_family_zero hs Y hzero i (hp p hpK) hx (hY i p hpK x hx)
    have h₁ := contDiffAt_partialTime (m := 1) hf
    have h₂ := contDiffAt_partialTime (F := fun t z => deriv (fun s => F s z) t) (m := 0) h₁
    exact ((h₂.continuousAt).comp (show ContinuousAt (fun z : Point n × Vec l => ((0:ℝ),z)) (p,x)
      from continuous_const.continuousAt.prodMk continuousAt_id)).continuousWithinAt
  · intro p hpK i j x y hx hy hxy
    have hy' := hY j p hpK y hy
    have hn : ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ 3
        (fun z : ℝ × Point n × Vec l => Y z.1 z.2.1 (A.param j z.2.2)) (t,p,y) :=
      (continuous_id.prodMk continuous_const).continuousAt.tendsto (hy'.eventually (by norm_num))
    have he : simonModelDisplacedAreaDensity A Y p i x =ᶠ[𝓝 0]
        simonModelDisplacedAreaDensity A Y p j y := by
      filter_upwards [hn] with t ht
      apply simonModelDisplacedAreaDensity_eq_of_overlap A hs Y p t hx hy hxy
      exact (ht.comp y (f := fun x => (t,p,x))
        (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt (by norm_num)
    exact he.deriv.deriv_eq

variable [CompactSpace Γ] {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {U : Set ↥(linkDegreeOneSubspace A k)}

omit [CompactSpace Γ] in
private theorem compare_displacedHessian (D : AnnularChartCover A)
    (Y : ℝ → Point n → Γ → Vec d) {B K : Set (Point n)}
    (hB : MeasurableSet B) (hBK : B ⊆ K) (hK : IsCompact K)
    (hg : ∀ i : Fin A.count, ContinuousOn (fun z : Point n × Vec l =>
      simonModelDisplacedAreaHessian A Y z.1 i z.2) (K ×ˢ (A.param i).source))
    (hc : ∀ p ∈ K, ∀ i j x y, x ∈ (A.param i).source → y ∈ (A.param j).source →
      A.param i x = A.param j y →
      simonModelDisplacedAreaHessian A Y p i x = simonModelDisplacedAreaHessian A Y p j y) :
    let f (i : Fin A.count) (z : Point n × Vec l) := z.1.1^(k-1) *
      (Real.sqrt (linkChartMetric (A.param i) z.2).det * simonModelDisplacedAreaHessian A Y z.1 i z.2)
    (∀ i : Fin D.count, IntegrableOn (f (D.index i)) (B ×ˢ simonPrecompactAngularCell D i)) ∧
      (∑ i : Fin D.count, ∫ z in B ×ˢ simonPrecompactAngularCell D i, f (D.index i) z) =
      ∫ p in B, simonWeightedDisplacedAreaHessian A k Y p := by
  intro f
  constructor
  · intro i
    apply integrableOn_simonPrecompactAngularCell D i hBK hK
    apply ((continuous_fst.comp continuous_fst).pow _).continuousOn.mul
    apply ContinuousOn.mul _ (hg _)
    exact (A.continuousOn_chartDensity _).comp continuous_snd.continuousOn fun _ hz => hz.2
  · let g (i : Fin A.count) (z : Point n × Vec l) := simonModelDisplacedAreaHessian A Y z.1 i z.2
    exact sum_integral_weightedPrecompactCell_eq_modelCell D (k-1) g hB hBK hK hg hc

/-- The derivative of the physical weak first variation is the polarization
of the link-integrated model Hessian over the same base. This comparison
passes from the precompact physical partition to the model atlas. -/
theorem HasSimonGaugeModelGeometry.hasDerivAt_simonPhysicalWeakAreaVariation
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (D : AnnularChartCover A) (a α : Point n → Vec d) (b β : Point n → linkDegreeOneSubspace A k)
    (H W : Point n → C(Γ,Vec d)) {B K : Set (Point n)}
    (hB : MeasurableSet B) (hBK : B ⊆ K) (hK : IsCompact K) (hp : ∀ p ∈ K, 0 < p.1)
    (ha : ∀ p ∈ K, ContDiffAt ℝ 3 a p) (hα : ∀ p ∈ K, ContDiffAt ℝ 3 α p)
    (hb : ∀ p ∈ K, ContDiffAt ℝ 3 b p) (hβ : ∀ p ∈ K, ContDiffAt ℝ 3 β p)
    (hH : ∀ i : Fin A.count, ∀ p ∈ K, ∀ x ∈ (A.param i).source,
      ContDiffAt ℝ 3 (fun z : Point n × Vec l => H z.1 (A.param i z.2)) (p,x))
    (hW : ∀ i : Fin A.count, ∀ p ∈ K, ∀ x ∈ (A.param i).source,
      ContDiffAt ℝ 3 (fun z : Point n × Vec l => W z.1 (A.param i z.2)) (p,x)) :
    HasDerivAt (fun s : ℝ => simonPhysicalWeakAreaVariation A D v B (s • a) α (s • b) β (s • H) W)
      (((∫ p in B, simonWeightedDisplacedAreaHessian A k (simonModelSliceDisplacement v (a+α) (b+β) (H+W)) p)
      - (∫ p in B, simonWeightedDisplacedAreaHessian A k (simonModelSliceDisplacement v (a-α) (b-β) (H-W)) p)) / 4) 0 := by
  let Y := simonModelSliceDisplacement v (a+α) (b+β) (H+W)
  let Z := simonModelSliceDisplacement v (a-α) (b-β) (H-W)
  let f (T : ℝ → Point n → Γ → Vec d) (i : Fin A.count) (z : Point n × Vec l) :=
    z.1.1^(k-1) * (Real.sqrt (linkChartMetric (A.param i) z.2).det * simonModelDisplacedAreaHessian A T z.1 i z.2)
  have zeroY (p : Point n) (θ : Γ) : Y 0 p θ = 0 := by
    simp [Y,simonModelSliceDisplacement,simonSlicePoint,hv,linkDirection,hs θ]
  have zeroZ (p : Point n) (θ : Γ) : Z 0 p θ = 0 := by
    simp [Z,simonModelSliceDisplacement,simonSlicePoint,hv,linkDirection,hs θ]
  have hY := displacedHessian_chart_data (A := A) hs Y zeroY hp (fun i p hp x hx =>
    hg.contDiffAt_modelSliceDisplacement_zero hU h₀ _ _ _ i hx ((ha p hp).add (hα p hp))
      ((hb p hp).add (hβ p hp)) ((hH i p hp x hx).add (hW i p hp x hx)))
  have hZ := displacedHessian_chart_data (A := A) hs Z zeroZ hp (fun i p hp x hx =>
    hg.contDiffAt_modelSliceDisplacement_zero hU h₀ _ _ _ i hx ((ha p hp).sub (hα p hp))
      ((hb p hp).sub (hβ p hp)) ((hH i p hp x hx).sub (hW i p hp x hx)))
  obtain ⟨intY,sumY⟩ := compare_displacedHessian (k := k) D Y hB hBK hK hY.1 hY.2
  obtain ⟨intZ,sumZ⟩ := compare_displacedHessian (k := k) D Z hB hBK hK hZ.1 hZ.2
  change HasDerivAt _ (((∫ p in B, simonWeightedDisplacedAreaHessian A k Y p) -
    (∫ p in B, simonWeightedDisplacedAreaHessian A k Z p)) / 4) _
  rw [← sumY,← sumZ,← Finset.sum_sub_distrib,Finset.sum_div]
  unfold simonPhysicalWeakAreaVariation
  apply HasDerivAt.fun_sum
  intro j _
  let L := Metric.closedBall (D.center j) (D.radius j)
  let C := simonPrecompactAngularCell D j
  have hsL : L ⊆ (A.param (D.index j)).source := closedBall_subset_simonAngularSource D j
  have hpatch := hg.hasDerivAt_integral_physicalFieldFirstVariation hU h₀ hv a α b β H W (D.index j)
    (hB.prod (measurableSet_simonPrecompactAngularCell D j))
    (prod_mono hBK (simonPrecompactAngularCell_subset_closedBall D j)) (hK.prod (isCompact_closedBall _ _))
    (fun z hz => hp z.1 hz.1) (fun _ hz => hsL hz.2)
    (fun _ hz => ha _ hz.1) (fun _ hz => hα _ hz.1) (fun _ hz => hb _ hz.1) (fun _ hz => hβ _ hz.1)
    (fun z hz => hH _ z.1 hz.1 z.2 (hsL hz.2)) (fun z hz => hW _ z.1 hz.1 z.2 (hsL hz.2))
  apply hpatch.congr_deriv
  change _ = ((∫ z in B ×ˢ C, f Y (D.index j) z) - (∫ z in B ×ˢ C, f Z (D.index j) z))/4
  rw [← integral_sub (intY j) (intZ j),← integral_div]
  apply setIntegral_congr_fun (hB.prod (measurableSet_simonPrecompactAngularCell D j))
  intro z _
  dsimp only [f,Y,Z]
  ring

end
end Schauder.Analyticity
