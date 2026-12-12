import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonModelAreaJacobiOnCylinder
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPrecompactAngularIntegral
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonConstantCylinderFubini

/-! # Domination of compactly supported area variations -/

namespace Schauder.Analyticity

open Set MeasureTheory Filter Metric
open scoped Topology
noncomputable section

open private hasDerivAt_timeSlice from Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraphVariation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem contDiffAt_partialTime {F : ℝ → X → ℝ} {z : ℝ × X} {m : ℕ}
    (hF : ContDiffAt ℝ (m + 1 : ℕ) F.uncurry z) :
    ContDiffAt ℝ m (fun w : ℝ × X => deriv (fun s => F s w.2) w.1) z := by
  apply ((hF.fderiv_right (m := m) (by simp)).clm_apply
    (contDiffAt_const (c := ((1 : ℝ), (0 : X))))).congr_of_eventuallyEq
  filter_upwards [hF.eventually (by simp)] with w hw
  exact (hasDerivAt_timeSlice (hw.differentiableAt (by simp))).deriv

private def timeJetNorm (F : ℝ → X → ℝ) (z : ℝ × X) : ℝ :=
  ‖F z.1 z.2‖ + ‖deriv (fun s => F s z.2) z.1‖ + ‖deriv (deriv (fun s => F s z.2)) z.1‖

private theorem continuousAt_timeJetNorm {F : ℝ → X → ℝ} {z : ℝ × X}
    (hF : ContDiffAt ℝ 2 F.uncurry z) : ContinuousAt (timeJetNorm F) z := by
  have hD := contDiffAt_partialTime (m := 1) hF
  have hDD := contDiffAt_partialTime (F := fun t x => deriv (fun s => F s x) t) (m := 0) hD
  exact (hF.continuousAt.norm.add hD.continuousAt.norm).add hDD.continuousAt.norm

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- A uniform interval and a single derivative bound on a finite compact
chart cover. Local agreement on overlaps transports both to every original
chart, including charts with unbounded coordinate domain. -/
private theorem uniform_timeJetNorm_on_link
    (C : AnnularChartCover A) {K : Set (Point n)} (hK : IsCompact K)
    (F : Fin A.count → ℝ → Point n × Vec l → ℝ)
    (P : Fin A.count → ℝ × Point n × Vec l → Prop)
    (hP : ∀ j p, p ∈ K → ∀ y ∈ closedBall (C.center j) (C.radius j),
      ∀ᶠ w in 𝓝 (0,p,y), P (C.index j) w ∧ ContDiffAt ℝ 2 (F (C.index j)).uncurry w)
    (hmatch : ∀ {i j : Fin A.count} {t : ℝ} {p : Point n} {x y : Vec l},
      x ∈ (A.param i).source → y ∈ (A.param j).source → A.param i x = A.param j y →
      P j (t,p,y) →
      (F i).uncurry =ᶠ[𝓝 (t,p,x)] fun z => F j z.1
        (z.2.1, (A.param j).symm (A.param i z.2.2))) :
    ∃ r : ℝ, 0 < r ∧ ∃ B : ℝ, ∀ i t, t ∈ ball 0 r → ∀ p ∈ K,
      ∀ x ∈ (A.param i).source, ContDiffAt ℝ 2 (F i).uncurry (t,p,x) ∧
        timeJetNorm (F i) (t,p,x) ≤ B := by
  classical
  let L (j : Fin C.count) := K ×ˢ closedBall (C.center j) (C.radius j)
  have hL (j) : IsCompact (L j) := hK.prod (isCompact_closedBall _ _)
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, ∀ z ∈ L j,
      P (C.index j) (t,z) ∧ ContDiffAt ℝ 2 (F (C.index j)).uncurry (t,z) :=
    eventually_all.mpr fun j => (hL j).eventually_forall_of_forall_eventually
      fun z hz => hP j z.1 hz.1 z.2 hz.2
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he
  have hb (j : Fin C.count) := ((isCompact_closedBall (0:ℝ) r).prod (hL j)).bddAbove_image
    (f := timeJetNorm (F (C.index j))) (fun z hz =>
      (continuousAt_timeJetNorm ((hball hz.1 j z.2 hz.2).2)).continuousWithinAt)
  choose M hM using hb
  refine ⟨r,hr,∑ j, |M j|,?_⟩
  intro i t ht p hp x hx
  obtain ⟨j,y,hy,hyx⟩ := C.covers (A.param i x)
  let f := A.param (C.index j)
  let e := A.param i
  let H := fun z : ℝ × Point n × Vec l => (z.1,z.2.1,f.symm (e z.2.2))
  have hys := closedBall_subset_simonAngularSource C j (ball_subset_closedBall hy)
  have htgt : e x ∈ f.target := hyx ▸ f.map_source hys
  have hxy : f.symm (e x) = y := by rw [← show f y = e x from hyx, f.left_inv hys]
  have hc := hball (ball_subset_closedBall ht) j (p,y) ⟨hp,ball_subset_closedBall hy⟩
  have hag := hmatch hx hys hyx.symm hc.1
  have htrans : ContDiffAt ℝ 2 (fun u => f.symm (e u)) x := A.contDiffAt_transition hx htgt 2
  have hxx : ContDiffAt ℝ 2 (fun z : ℝ × Point n × Vec l => z.2.2) (t,p,x) :=
    contDiffAt_snd.comp _ contDiffAt_snd
  have hcoord := htrans.comp (t,p,x) hxx
  have hmap : ContDiffAt ℝ 2 H (t,p,x) := contDiffAt_fst.prodMk
    ((contDiffAt_fst.comp _ contDiffAt_snd).prodMk hcoord)
  have hval : H (t,p,x) = (t,p,y) := by simp only [H,hxy]
  have hsm : ContDiffAt ℝ 2 (F (C.index j)).uncurry (H (t,p,x)) := hval ▸ hc.2
  have htime : (fun s => F i s (p,x)) =ᶠ[𝓝 t] fun s => F (C.index j) s (p,y) := by
    have hnear := (continuous_id.prodMk (continuous_const (y := (p,x)))).continuousAt.tendsto hag
    change (fun s => F i s (p,x)) =ᶠ[𝓝 t] (fun s => F (C.index j) s (p,f.symm (e x))) at hnear
    rwa [hxy] at hnear
  refine ⟨(hsm.comp _ hmap).congr_of_eventuallyEq hag,?_⟩
  calc
    timeJetNorm (F i) (t,p,x) = timeJetNorm (F (C.index j)) (t,p,y) := by
      simp only [timeJetNorm,htime.eq_of_nhds,htime.deriv_eq,htime.deriv.deriv_eq]
    _ ≤ M j := hM j ⟨(t,p,y),⟨ball_subset_closedBall ht,hp,ball_subset_closedBall hy⟩,rfl⟩
    _ ≤ |M j| := le_abs_self _
    _ ≤ _ := Finset.single_le_sum (fun j _ => abs_nonneg (M j)) (Finset.mem_univ j)


open private integrableOn_linkChartDensity from Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonConstantCylinderFubini

/-- A bounded joint time jet on the compact base is dominated in the full
atlas cell by its integrable Riemannian density. -/
private theorem dominatedAreaVariation_of_timeJetNorm
    {K : Set (Point n)} (hK : IsCompact K) (i : Fin A.count) (k : ℕ)
    {Ω : Set (Vec n)} (hΩ : MeasurableSet Ω) (F : ℝ → Point n × Vec l → ℝ) {r B : ℝ}
    (hr : 0 < r) (hF : ∀ t ∈ ball 0 r, ∀ p ∈ K, ∀ x ∈ (A.param i).source,
      ContDiffAt ℝ 2 F.uncurry (t,p,x) ∧ timeJetNorm F (t,p,x) ≤ B)
    (hout : ∀ p ∉ K, ∀ x t, F t (p,x) = 0) :
    DominatedAreaVariation (simonModelAreaCellMeasure A Ω i)
      (fun t z => z.1.1^(k-1) * (Real.sqrt (linkChartMetric (A.param i) z.2).det * F t z))
      (ball 0 r) ∧
    ∀ p, IntegrableOn (fun x => Real.sqrt (linkChartMetric (A.param i) x).det *
      deriv (deriv (fun s => F s (p,x))) 0) (A.integrationCell i) := by
  classical
  let J := fun x => Real.sqrt (linkChartMetric (A.param i) x).det
  let W := fun p : Point n => p.1^(k-1)
  let T := (Ioi (0:ℝ) ×ˢ Ω) ×ˢ A.integrationCell i
  have hT : MeasurableSet T := (measurableSet_Ioi.prod hΩ).prod (A.measurableSet_integrationCell i)
  have hμ : simonModelAreaCellMeasure A Ω i = (volume : Measure (Point n × Vec l)).restrict T := by
    rw [simonModelAreaCellMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hmem : ∀ᵐ z ∂simonModelAreaCellMeasure A Ω i, z ∈ T := hμ ▸ ae_restrict_mem hT
  let D (t : ℝ) (z : Point n × Vec l) := deriv (fun s => F s z) t
  let DD (t : ℝ) (z : Point n × Vec l) := deriv (fun s => D s z) t
  have hsm {t p x} (ht : t ∈ ball 0 r) (hx : x ∈ (A.param i).source) :
      ContDiffAt ℝ 2 F.uncurry (t,p,x) := by
    by_cases hp : p ∈ K
    · exact (hF t ht p hp x hx).1
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      have hv : Continuous (fun w : ℝ × Point n × Vec l => w.2.1) := continuous_fst.comp continuous_snd
      filter_upwards [hv.continuousAt.preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hp)] with z hz
      exact hout _ hz _ _
  have hD {t p x} (ht : t ∈ ball 0 r) (hx : x ∈ (A.param i).source) :
      ContDiffAt ℝ 1 D.uncurry (t,p,x) := contDiffAt_partialTime (m := 1) (hsm ht hx)
  have hDD {t p x} (ht : t ∈ ball 0 r) (hx : x ∈ (A.param i).source) :
      ContDiffAt ℝ 0 DD.uncurry (t,p,x) := contDiffAt_partialTime (m := 0) (hD ht hx)
  have hout' {p} (hp : p ∉ K) (x t) : D t (p,x) = 0 ∧ DD t (p,x) = 0 := by
    have he : (fun s => F s (p,x)) = fun _ => 0 := funext (hout p hp x)
    simp [D,DD,he]
  let M := K.indicator (fun p => ‖W p‖ * B)
  let g := fun z : Point n × Vec l => M z.1 * J z.2
  have hW : Continuous W := continuous_fst.pow _
  have hg : Integrable g (simonModelAreaCellMeasure A Ω i) := by
    have h₁ : Integrable M (volume : Measure (Point n)) :=
      ((hW.norm.mul continuous_const).continuousOn.integrableOn_compact hK).integrable_indicator hK.measurableSet
    exact h₁.integrableOn.mul_prod (integrableOn_linkChartDensity A i)
  have hJ : ContinuousOn J (A.param i).source := A.continuousOn_chartDensity i
  have hslt {G : ℝ → Point n × Vec l → ℝ} {t : ℝ}
      (hc : ∀ p x, x ∈ (A.param i).source → ContinuousAt G.uncurry (t,p,x))
      (hb : ∀ p x, x ∈ (A.param i).source → ‖G t (p,x)‖ ≤
        K.indicator (fun _ => B) p) :
      AEStronglyMeasurable (fun z : Point n × Vec l => W z.1 * (J z.2 * G t z))
        (simonModelAreaCellMeasure A Ω i) ∧
      ∀ z ∈ T, ‖W z.1 * (J z.2 * G t z)‖ ≤ g z := by
    constructor
    · rw [hμ]
      apply ContinuousOn.aestronglyMeasurable _ hT
      apply (hW.comp continuous_fst).continuousOn.mul
      apply (hJ.comp continuous_snd.continuousOn (fun z (hz : z ∈ T) => hz.2.1)).mul
      exact fun z hz => ((hc z.1 z.2 hz.2.1).comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
    · intro z hz
      have hJ₀ : 0 ≤ J z.2 := Real.sqrt_nonneg _
      have hm := hb z.1 z.2 hz.2.1
      simp only [norm_mul,Real.norm_of_nonneg hJ₀]
      change _ ≤ K.indicator (fun p => ‖W p‖ * B) z.1 * J z.2
      by_cases hp : z.1 ∈ K
      · rw [indicator_of_mem hp] at hm ⊢
        calc
          _ ≤ ‖W z.1‖ * (J z.2 * B) := by gcongr
          _ = _ := by ring
      · rw [indicator_of_notMem hp] at hm ⊢
        rw [norm_eq_zero.mp (le_antisymm hm (norm_nonneg _))]
        simp
  have bounds (t : ℝ) (ht : t ∈ ball 0 r) (p x) (hx : x ∈ (A.param i).source) :
      let u := K.indicator (fun _ => B) p
      ‖F t (p,x)‖ ≤ u ∧ ‖D t (p,x)‖ ≤ u ∧ ‖DD t (p,x)‖ ≤ u := by
    by_cases hp : p ∈ K
    · simp only [indicator_of_mem hp]
      have h := (hF t ht p hp x hx).2
      change ‖F t (p,x)‖ + ‖D t (p,x)‖ + ‖DD t (p,x)‖ ≤ B at h
      exact ⟨by linarith only [h,norm_nonneg (D t (p,x)),norm_nonneg (DD t (p,x))],
        by linarith only [h,norm_nonneg (F t (p,x)),norm_nonneg (DD t (p,x))],
        by linarith only [h,norm_nonneg (F t (p,x)),norm_nonneg (D t (p,x))]⟩
    · simp [hp,hout p hp x t,(hout' hp x t).1,(hout' hp x t).2]
  have hf₀ t ht := hslt (G := F) (t := t) (fun _ _ hx => (hsm ht hx).continuousAt)
    (fun p x hx => (bounds t ht p x hx).1)
  have hf₁ t ht := hslt (G := D) (t := t) (fun _ _ hx => (hD ht hx).continuousAt)
    (fun p x hx => (bounds t ht p x hx).2.1)
  have hf₂ t ht := hslt (G := DD) (t := t) (fun _ _ hx => (hDD ht hx).continuousAt)
    (fun p x hx => (bounds t ht p x hx).2.2)
  constructor
  · constructor
    · intro t ht
      exact hg.mono' (hf₀ t ht).1 (hmem.mono (fun z hz => (hf₀ t ht).2 z hz))
    · intro t ht
      simp only [deriv_const_mul_field]
      exact hg.mono' (hf₁ t ht).1 (hmem.mono (fun z hz => (hf₁ t ht).2 z hz))
    · intro t ht
      simp only [deriv_const_mul_field',deriv_const_mul_field]
      exact (hf₂ t ht).1
    · filter_upwards [hmem] with z hz t ht
      exact contDiffAt_const.mul (contDiffAt_const.mul ((hsm ht hz.2.1).comp t
        (contDiffAt_id.prodMk contDiffAt_const)))
    · refine ⟨g,hg,?_⟩
      filter_upwards [hmem] with z hz t ht
      simpa only [deriv_const_mul_field] using (hf₁ t ht).2 z hz
    · refine ⟨g,hg,?_⟩
      filter_upwards [hmem] with z hz t ht
      simpa only [deriv_const_mul_field',deriv_const_mul_field] using (hf₂ t ht).2 z hz
  · intro p
    have ht : (0:ℝ) ∈ ball 0 r := mem_ball_self hr
    apply ((integrableOn_linkChartDensity A i).const_mul (K.indicator (fun _ => B) p)).mono'
    · apply ContinuousOn.aestronglyMeasurable _ (A.measurableSet_integrationCell i)
      have hJ' : ContinuousOn J (A.integrationCell i) := hJ.mono fun _ hx => hx.1
      apply hJ'.mul
      intro x hx
      have hc : ContinuousAt (fun y : Vec l => ((0:ℝ),p,y)) x :=
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt
      have hcomp := (hDD (p := p) ht hx.1).continuousAt.comp (f := fun y : Vec l => ((0:ℝ),p,y)) (x := x) hc
      exact hcomp.continuousWithinAt
    · filter_upwards [ae_restrict_mem (A.measurableSet_integrationCell i)] with x hx
      change ‖J x * DD 0 (p,x)‖ ≤ K.indicator (fun _ => B) p * J x
      rw [norm_mul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_comm]
      exact mul_le_mul_of_nonneg_right (bounds 0 ht p x hx.1).2.2 (Real.sqrt_nonneg _)

end
end Schauder.Analyticity
