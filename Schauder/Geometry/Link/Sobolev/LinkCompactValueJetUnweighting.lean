import Schauder.Geometry.Link.Jets.LinkLocalCoordinateJetReconstruction
import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge
import Batteries.Tactic.OpenPrivate

namespace Schauder

open MeasureTheory
open scoped ENNReal InnerProductSpace

open private Schauder.exists_localScalarLpMultiplier from Schauder.Geometry.Link.Jets.LinkLocalCoordinateJetReconstruction

noncomputable section

/-- On a compact subset of a chart source, removing the value-jet density is a bounded linear operation. -/
theorem LinkAtlas.exists_localUnweightedLinkValueCLM
    {l d s : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (i : Fin A.count)
    {K : Set (Vec l)} (hK : IsCompact K) (hKs : K ⊆ (A.param i).source) :
    ∃ T : LinkSobolev A s →L[ℝ] Lp (Vec d) 2 (volume : Measure (Vec l)),
      ∀ u : LinkSobolev A s, ∀ᵐ p ∂(volume : Measure (Vec l)),
        (T u) p = K.indicator (fun q =>
          (Real.sqrt (Real.sqrt (linkChartMetric (A.param i) q).det))⁻¹ •
            (linkJetComponent A u 0 (Nat.zero_le s) i Fin.elim0) q) p := by
  let μ : Measure (Vec l) := volume
  let E := Lp (Vec d) 2 μ
  let w (p : Vec l) := Real.sqrt (Real.sqrt (linkChartMetric (A.param i) p).det)
  let r (p : Vec l) := (w p)⁻¹
  let c := K.indicator r
  have hw_pos (p : Vec l) (hp : p ∈ K) : 0 < w p :=
    A.chartJetWeight_pos (hKs hp)
  have hw_cont : ContinuousOn w K := by
    intro p hp
    let f (q : Vec l) := ((A.param i) q).val
    have hf : ContDiffAt ℝ 1 f p :=
      (A.smooth_param i 1).contDiffAt ((A.param i).open_source.mem_nhds (hKs hp))
    have hD : ContinuousAt (fderiv ℝ f) p := by
      first
      | exact hf.continuousAt_fderiv (by norm_num)
      | exact hf.continuousAt_fderiv
      | exact (hf.fderiv_right (m := 0) (by norm_num)).continuousAt
    have hvec (a : Fin l) :
        ContinuousAt (fun q => linkChartVector (A.param i) a q) p := by
      change ContinuousAt (fun q => fderiv ℝ f q (EuclideanSpace.single a 1)) p
      exact hD.clm_apply continuousAt_const
    have hentry (a b : Fin l) :
        ContinuousAt (fun q => linkChartMetric (A.param i) q a b) p := by
      change ContinuousAt (fun q =>
        ⟪linkChartVector (A.param i) a q, linkChartVector (A.param i) b q⟫_ℝ) p
      exact (hvec a).inner (hvec b)
    have hmetric : ContinuousAt (fun q => linkChartMetric (A.param i) q) p :=
      continuousAt_pi.mpr fun a => continuousAt_pi.mpr fun b => hentry a b
    have hdet : ContinuousAt (fun q => (linkChartMetric (A.param i) q).det) p := by
      first
      | exact Matrix.continuous_det.continuousAt.comp hmetric
      | exact hmetric.matrix_det
      | exact hmetric.det
      | fun_prop
      | classical
        simp only [Matrix.det_apply]
        fun_prop
    exact (Real.continuous_sqrt.continuousAt.comp
      (Real.continuous_sqrt.continuousAt.comp hdet)).continuousWithinAt
  have hr : ContinuousOn r K := by
    intro p hp
    exact (hw_cont p hp).inv₀ (ne_of_gt (hw_pos p hp))
  -- A bound on the compact image also covers the case `K = ∅`.
  obtain ⟨D, hD⟩ : BddAbove ((fun p => ‖r p‖) '' K) :=
    (hK.image_of_continuousOn hr.norm).bddAbove
  have hbound (p : Vec l) : |c p| ≤ |D| := by
    by_cases hp : p ∈ K
    · change |K.indicator r p| ≤ |D|
      rw [Set.indicator_of_mem hp, ← Real.norm_eq_abs]
      exact (hD (Set.mem_image_of_mem _ hp)).trans (le_abs_self D)
    · change |K.indicator r p| ≤ |D|
      rw [Set.indicator_of_notMem hp, abs_zero]
      exact abs_nonneg D
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  have hc : Measurable c := by
    intro S hS
    have hrK : Measurable (fun x : K => r x) :=
      (continuousOn_iff_continuous_restrict.mp hr).measurable
    have hinter : MeasurableSet (K ∩ r ⁻¹' S) := by
      have heq : (Subtype.val : K → Vec l) '' ((fun x : K => r x) ⁻¹' S) =
          K ∩ r ⁻¹' S := by
        ext p
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x.property, hx⟩
        · rintro ⟨hp, hpS⟩
          exact ⟨⟨p, hp⟩, hpS, rfl⟩
      rw [← heq]
      exact (MeasurableEmbedding.subtype_coe hKmeas).measurableSet_image' (hrK hS)
    by_cases hzero : (0 : ℝ) ∈ S
    · have heq : c ⁻¹' S = (K ∩ r ⁻¹' S) ∪ Kᶜ := by
        ext p
        by_cases hp : p ∈ K <;> simp [c, hp, hzero]
      rw [heq]
      exact hinter.union hKmeas.compl
    · have heq : c ⁻¹' S = K ∩ r ⁻¹' S := by
        ext p
        by_cases hp : p ∈ K <;> simp [c, hp, hzero]
      rw [heq]
      exact hinter
  obtain ⟨M, _, hM⟩ := Schauder.exists_localScalarLpMultiplier (μ := μ) (d := d)
    c hc |D| (abs_nonneg D) hbound
  let t : LinkJetIndex A s := ⟨⟨0, Nat.zero_lt_succ s⟩, (i, Fin.elim0)⟩
  let P : LinkSobolev A s →L[ℝ] E :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : LinkJetIndex A s => E)
      t).comp (linkSobolevSubspace A s).subtypeL
  refine ⟨M.comp P, ?_⟩
  intro u
  filter_upwards [hM (P u)] with p hp
  change (M (P u)) p =
    K.indicator (fun q => r q • (linkJetComponent A u 0 (Nat.zero_le s) i Fin.elim0) q) p
  rw [hp]
  change (K.indicator r p) • (linkJetComponent A u 0 (Nat.zero_le s) i Fin.elim0) p =
    K.indicator (fun q => r q • (linkJetComponent A u 0 (Nat.zero_le s) i Fin.elim0) q) p
  by_cases hpK : p ∈ K
  · simp only [Set.indicator_of_mem hpK]
  · simp only [Set.indicator_of_notMem hpK, zero_smul]

end

end Schauder
