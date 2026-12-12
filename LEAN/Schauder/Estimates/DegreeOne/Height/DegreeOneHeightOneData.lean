import Schauder.Estimates.DegreeOne.Reduction.DegreeOneFlatChart
import Schauder.PDE.Radial.Lifting.RadialLiftSourceIntegrability

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology RealInnerProductSpace

theorem degree_one_height_one_integrable_data :
∀ {n d : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1)
    (M K : ℝ≥0) (z f : Point n → Vec d),
    ContinuousOn z (cylinder n 1) → ContinuousOn f (cylinder n 1) →
    (∀ p ∈ cylinder n 1, ‖p.1 • z p‖ ≤ (M : ℝ)) →
    (∀ p ∈ cylinder n 1, ‖f p‖ ≤ (K : ℝ) * p.1 ^ (α : ℝ)) →
    let D : Set (Point n) := doubledUnit n
    let W (p : Point n) : Vec d := p.1 • z (|p.1|, p.2)
    let F (p : Point n) : Vec d := p.1⁻¹ • f (|p.1|, p.2)
    IntegrableOn W D ∧ IntegrableOn F D ∧ (∀ p ∈ D, ‖W p‖ ≤ (M : ℝ)) := by
  classical
  intro n d α hα hα₁ M K z f hz hf hzBound hfBound D W F
  have measurable_indicator_of_continuousOn
      {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
      {s : Set X} {u : X → Vec d} (hs : MeasurableSet s) (hu : ContinuousOn u s) :
      Measurable (s.indicator u) := by
    have hm : Measurable (fun x : s => u x) :=
      (continuousOn_iff_continuous_restrict.mp hu).measurable
    intro t ht
    have hst : MeasurableSet (s ∩ u ⁻¹' t) := by
      have he : Subtype.val '' ((fun x : s => u x) ⁻¹' t) = s ∩ u ⁻¹' t := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y.property, hy⟩
        · rintro ⟨hx, hux⟩
          exact ⟨⟨x, hx⟩, hux, rfl⟩
      rw [← he]
      exact (MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr (hm ht)
    by_cases h0 : (0 : Vec d) ∈ t
    · have he : s.indicator u ⁻¹' t = (s ∩ u ⁻¹' t) ∪ sᶜ := by
        ext x
        by_cases hx : x ∈ s <;> simp [Set.indicator, hx, h0]
      rw [he]
      exact hst.union hs.compl
    · have he : s.indicator u ⁻¹' t = s ∩ u ⁻¹' t := by
        ext x
        by_cases hx : x ∈ s <;> simp [Set.indicator, hx, h0]
      rwa [he]

  have hD : MeasurableSet D := (doubledUnit n).isOpen.measurableSet
  let S : Set (Point n) := D ∩ {p | p.1 ≠ 0}
  have hS : MeasurableSet S :=
    hD.inter ((measurableSet_singleton (0 : ℝ)).compl.preimage continuous_fst.measurable)
  let J : Point n → Point n := fun p => (|p.1|, p.2)
  have hJ : Continuous J := continuous_fst.abs.prodMk continuous_snd
  have hJS : MapsTo J S (cylinder n 1) := by
    intro p hp
    have hpD : p.1 ∈ Set.Ioo (-1 : ℝ) 1 ∧ p.2 ∈ Metric.ball 0 1 := hp.1
    exact ⟨⟨abs_pos.mpr hp.2, abs_lt.mpr hpD.1⟩, hpD.2⟩
  have hWcont : ContinuousOn W S := by
    change ContinuousOn (fun p : Point n => p.1 • z (J p)) S
    exact continuous_fst.continuousOn.smul (hz.comp hJ.continuousOn hJS)
  have hWmeas : AEStronglyMeasurable W (volume.restrict D) := by
    refine (measurable_indicator_of_continuousOn hS hWcont).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem hD] with p hp
    by_cases hp₀ : p.1 = 0
    · have hpS : p ∉ S := fun h => h.2 hp₀
      rw [Set.indicator_of_notMem hpS]
      simp [W, hp₀]
    · exact Set.indicator_of_mem (show p ∈ S from ⟨hp, hp₀⟩) _
  have hWbound : ∀ p ∈ D, ‖W p‖ ≤ (M : ℝ) := by
    intro p hp
    by_cases hp₀ : p.1 = 0
    · simpa [W, hp₀] using M.coe_nonneg
    · calc
        ‖W p‖ = ‖(J p).1 • z (J p)‖ := by
          change ‖p.1 • z (J p)‖ = ‖|p.1| • z (J p)‖
          simp only [norm_smul, Real.norm_eq_abs, abs_abs]
        _ ≤ (M : ℝ) := hzBound (J p) (hJS ⟨hp, hp₀⟩)
  have hc : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : Vec n) 1) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hDc : D ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : Vec n) 1 := by
    intro p hp
    have hpD : p.1 ∈ Set.Ioo (-1 : ℝ) 1 ∧ p.2 ∈ Metric.ball 0 1 := hp
    exact ⟨⟨hpD.1.1.le, hpD.1.2.le⟩, Metric.ball_subset_closedBall hpD.2⟩
  have hvol : volume D < ⊤ := (measure_mono hDc).trans_lt hc.measure_lt_top
  letI : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact hvol⟩
  have hWint : IntegrableOn W D := by
    have hM : Integrable (fun _ : Point n => (M : ℝ)) (volume.restrict D) :=
      integrable_const _
    refine hM.mono' hWmeas ?_
    filter_upwards [ae_restrict_mem hD] with p hp
    exact hWbound p hp

  let L : Vec (1 + n) ≃L[ℝ] Vec 1 × Vec n := EuclideanSpace.finAddEquivProd
  let P : Vec 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  let A : Vec (1 + n) ≃L[ℝ] Point n :=
    L.trans (P.prodCongr (ContinuousLinearEquiv.refl ℝ (Vec n)))
  let B : (Vec 1 × Vec n) ≃L[ℝ] Point n := L.symm.trans A
  obtain ⟨hAvol, hA, hAnorm, _⟩ := degree_one_flatChart_properties n
  have hLvol : MeasurePreserving L := (finAddEquivProd_volume_and_norm 1 n).1
  have hBL : (B : Vec 1 × Vec n → Point n) ∘ L = A := by
    funext x
    change A (L.symm (L x)) = A x
    rw [L.symm_apply_apply]
  have hBvol : MeasurePreserving (B : Vec 1 × Vec n → Point n) volume volume := by
    refine ⟨B.continuous.measurable, ?_⟩
    rw [← hLvol.map_eq, Measure.map_map B.continuous.measurable hLvol.measurable, hBL]
    exact hAvol.map_eq
  have hBemb : MeasurableEmbedding B :=
    B.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hB₂ (q : Vec 1 × Vec n) : (B q).2 = q.2 := by
    change (A (L.symm q)).2 = q.2
    rw [hA, L.apply_symm_apply]
  have hBnorm (q : Vec 1 × Vec n) : |(B q).1| = ‖q.1‖ := by
    change |(A (L.symm q)).1| = ‖q.1‖
    rw [hAnorm, L.apply_symm_apply]
  let U : Set (Vec 1 × Vec n) := Metric.ball 0 1 ×ˢ Metric.ball 0 1
  have hpre : (B : Vec 1 × Vec n → Point n) ⁻¹' D = U := by
    ext q
    change ((-1 < (B q).1 ∧ (B q).1 < 1) ∧ (B q).2 ∈ Metric.ball 0 1) ↔
      (q.1 ∈ Metric.ball 0 1 ∧ q.2 ∈ Metric.ball 0 1)
    rw [← abs_lt, hBnorm, hB₂]
    simp only [Metric.mem_ball, dist_zero_right]
  have hU : MeasurableSet U := Metric.isOpen_ball.measurableSet.prod
    Metric.isOpen_ball.measurableSet
  let T : Set (Vec 1 × Vec n) := U ∩ {q | q.1 ≠ 0}
  have hT : MeasurableSet T :=
    hU.inter ((measurableSet_singleton (0 : Vec 1)).compl.preimage continuous_fst.measurable)
  let Q : Vec 1 × Vec n → Point n := fun q => (‖q.1‖, q.2)
  have hQ : Continuous Q := continuous_fst.norm.prodMk continuous_snd
  have hQT : MapsTo Q T (cylinder n 1) := by
    intro q hq
    exact ⟨⟨norm_pos_iff.mpr hq.2, by
      simpa only [Metric.mem_ball, dist_zero_right] using hq.1.1⟩, hq.1.2⟩
  let s : Vec 1 × Vec n → ℝ := fun q => (B q).1 / ‖q.1‖
  let g : Vec 1 × Vec n → Vec d := fun q => s q • f (Q q)
  let G : Vec 1 × Vec n → Vec d := T.indicator g
  have hscont : ContinuousOn s T :=
    (continuous_fst.comp B.continuous).continuousOn.div
      continuous_fst.norm.continuousOn (fun q hq => norm_ne_zero_iff.mpr hq.2)
  have hgcont : ContinuousOn g T := hscont.smul (hf.comp hQ.continuousOn hQT)
  have hGmeas : AEStronglyMeasurable G (volume.restrict U) :=
    (measurable_indicator_of_continuousOn hT hgcont).aestronglyMeasurable
  have hGbound : ∀ q ∈ U, q.1 ≠ 0 → ‖G q‖ ≤ (K : ℝ) * ‖q.1‖ ^ (α : ℝ) := by
    intro q hq hq₀
    have hqT : q ∈ T := ⟨hq, hq₀⟩
    have hs : ‖s q‖ = 1 := by
      change ‖(B q).1 / ‖q.1‖‖ = 1
      rw [Real.norm_eq_abs, abs_div, hBnorm, abs_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hq₀)]
    change ‖T.indicator g q‖ ≤ _
    rw [Set.indicator_of_mem hqT]
    change ‖s q • f (Q q)‖ ≤ _
    rw [norm_smul, hs, one_mul]
    exact hfBound (Q q) (hQT hqT)
  have hGint : IntegrableOn (fun q => ‖q.1‖⁻¹ • G q) U :=
    integrableOn_radialLift_div_radius 1 n d (by decide) α hα hα₁
      1 zero_lt_one K G hGmeas hGbound
  have hFB : IntegrableOn (F ∘ B) ((B : Vec 1 × Vec n → Point n) ⁻¹' D) := by
    rw [hpre]
    refine hGint.congr ?_
    filter_upwards [ae_restrict_mem hU] with q hq
    change ‖q.1‖⁻¹ • G q = (B q).1⁻¹ • f (|(B q).1|, (B q).2)
    by_cases hq₀ : q.1 = 0
    · have hB₀ : (B q).1 = 0 := abs_eq_zero.mp (by rw [hBnorm, hq₀, norm_zero])
      simp [hq₀, hB₀]
    · have hr : ‖q.1‖ ≠ 0 := norm_ne_zero_iff.mpr hq₀
      have ht : (B q).1 ≠ 0 := by
        intro ht
        apply hr
        rw [← hBnorm, ht, abs_zero]
      have hsq : ‖q.1‖ ^ 2 = (B q).1 ^ 2 := by rw [← hBnorm, sq_abs]
      have hsign : ‖q.1‖⁻¹ * s q = (B q).1⁻¹ := by
        change ‖q.1‖⁻¹ * ((B q).1 / ‖q.1‖) = (B q).1⁻¹
        field_simp [hr, ht] <;> nlinarith only [hsq]
      have hGq : G q = s q • f (Q q) :=
        Set.indicator_of_mem (show q ∈ T from ⟨hq, hq₀⟩) _
      rw [hBnorm, hB₂]
      change ‖q.1‖⁻¹ • G q = (B q).1⁻¹ • f (Q q)
      rw [hGq, smul_smul, hsign]
  refine ⟨hWint, ?_, hWbound⟩
  first
  | exact (hBvol.integrableOn_comp_preimage hBemb).mp hFB
  | exact (hBvol.integrableOn_comp_preimage hBemb).mpr hFB
  | exact (hBvol.integrableOn_comp_preimage hBemb (f := F) (s := D)).mp hFB
  | exact (hBvol.integrableOn_comp_preimage hBemb (f := F) (s := D)).mpr hFB

end Schauder
