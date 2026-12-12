import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartAreaDistortion
import Schauder.Analyticity.ProjectedSystem.AreaVariation.HausdorffAreaLinear
import Schauder.Analyticity.ProjectedSystem.AreaVariation.StationaryRegularArea

/-! # Area density of a regular multiplicity-one point

On a regular chart, compare ambient balls with balls in the frozen tangent
plane. One distortion factor enters through the radius and one through the
area, and both can be taken arbitrarily close to one.
-/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

variable {N D : ℕ}

private theorem hausdorffArea_range_inter_ball
    (T : Vec N →L[ℝ] Vec D) (hT : Function.Injective T) (p : Vec N) (r : ℝ) :
    hausdorffArea N (range T ∩ ball (T p) r) = volume (ball (0 : Vec N) r) := by
  let V := T.range
  have hdim : Module.finrank ℝ V = N := by
    change Module.finrank ℝ T.toLinearMap.range = N
    rw [LinearMap.finrank_range_of_inj (f := T.toLinearMap) hT]
    simp [Vec]
  let E := (stdOrthonormalBasis ℝ V).reindex (finCongr hdim)
  let ι : Vec N →ₗᵢ[ℝ] Vec D := V.subtypeₗᵢ.comp E.repr.symm.toLinearIsometry
  let c : Vec N := E.repr ⟨T p, ⟨p, rfl⟩⟩
  have hc : ι c = T p := by simp [ι, c]
  have himage : ι '' ball c r = range T ∩ ball (T p) r := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨(E.repr.symm u).property, ?_⟩
      rw [← hc, mem_ball, ι.isometry.dist_eq]
      exact hu
    · rintro ⟨hy, hball⟩
      let u : Vec N := E.repr ⟨y, hy⟩
      have hu : ι u = y := by simp [ι, u]
      refine ⟨u, ?_, hu⟩
      rw [mem_ball, ← ι.isometry.dist_eq u c, hu, hc]
      exact hball
  rw [← himage, hausdorffArea_image_isometry ι.isometry, Measure.addHaar_ball_center]

private theorem volume_ball_scale (s : ℝ) (hs : 0 < s) :
    volume (ball (0 : Vec N) s) =
      ENNReal.ofReal s ^ N * volume (ball (0 : Vec N) 1) := by
  have h := Measure.addHaar_ball_of_pos (volume : Measure (Vec N)) (0 : Vec N) hs
  rw [show Module.finrank ℝ (Vec N) = N by simp [Vec], ENNReal.ofReal_pow hs.le] at h
  exact h

private theorem eventually_areaRatio_bounds_of_regularArea
    {S : Set (Vec D)} {μ : Measure (Vec D)}
    (hArea : μ = (hausdorffArea N).restrict (regularSet N S))
    {x : Vec D} (hx : x ∈ regularSet N S) (L : ℝ≥0) (hL : 1 < L) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      (((L : ℝ≥0∞) ^ N) ^ 2)⁻¹ ≤
        μ (ball x r) / (volume (ball (0 : Vec N) 1) * ENNReal.ofReal r ^ N) ∧
      μ (ball x r) / (volume (ball (0 : Vec N) 1) * ENNReal.ofReal r ^ N) ≤
        ((L : ℝ≥0∞) ^ N) ^ 2 := by
  obtain ⟨hxS, e, hxe, hSmooth, hRank⟩ := hx
  let p : Vec N := e.symm ⟨x, hxS⟩
  let f : Vec N → Vec D := fun u => (e u).val
  let T := fderiv ℝ f p
  have hp := e.map_target hxe
  have hep : e p = (⟨x, hxS⟩ : S) := e.right_inv hxe
  have hfp : f p = x := congrArg Subtype.val hep
  have hF : ContDiffAt ℝ 1 f p := (hSmooth 1).contDiffAt (e.open_source.mem_nhds hp)
  have hinj : Function.Injective T := hRank p hp
  obtain ⟨δ₀, hδ₀, hChord₀⟩ := exists_ball_dist_image_bounds f hF hinj L hL
  obtain ⟨δ₁, hδ₁, hSource⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds hp)
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have hδSource := (ball_subset_ball (min_le_right δ₀ δ₁)).trans hSource
  have hChord (u z : Vec N) (hu : u ∈ ball p δ) (hz : z ∈ ball p δ) :=
    hChord₀ u (ball_subset_ball (min_le_left δ₀ δ₁) hu) z (ball_subset_ball (min_le_left δ₀ δ₁) hz)
  have hChart : Filter.map f (𝓝 p) = 𝓝[S] x := by
    change Filter.map (Subtype.val ∘ e) (𝓝 p) = _
    rw [← Filter.map_map, e.map_nhds_eq hp, hep, map_nhds_subtype_val]
  have hImage : f '' ball p δ ∈ 𝓝[S] x :=
    hChart ▸ image_mem_map (ball_mem_nhds p hδ)
  obtain ⟨a, ha, hEnough⟩ := Metric.mem_nhdsWithin_iff.mp hImage
  have hInd : Topology.IsInducing T :=
    (LinearMap.isClosedEmbedding_of_injective (f := T.toLinearMap)
      (LinearMap.ker_eq_bot.mpr hinj)).isEmbedding.isInducing
  have hNear : ball p δ ∈ Filter.comap T (𝓝 (T p)) :=
    hInd.nhds_eq_comap p ▸ ball_mem_nhds p hδ
  obtain ⟨U, hU, hInverse⟩ := Filter.mem_comap.mp hNear
  obtain ⟨b, hb, hBallU⟩ := Metric.mem_nhds_iff.mp hU
  have hLpos : 0 < (L : ℝ) := zero_lt_one.trans (show (1 : ℝ) < L from hL)
  filter_upwards [Ioo_mem_nhdsGT (lt_min ha hb)] with r hr
  have hra : r ≤ a := hr.2.le.trans (min_le_left a b)
  have hrb : r ≤ b := hr.2.le.trans (min_le_right a b)
  let B : Set (Vec N) := ball p δ ∩ f ⁻¹' ball x r
  have himage : f '' B = ball x r ∩ regularSet N S := by
    ext y
    constructor
    · rintro ⟨u, ⟨hu, huf⟩, rfl⟩
      exact ⟨huf, (e u).property, e, e.map_source (hδSource hu), hSmooth, hRank⟩
    · rintro ⟨hy, ⟨hyS, _⟩⟩
      obtain ⟨u, hu, hEq⟩ := hEnough ⟨ball_subset_ball hra hy, hyS⟩
      refine ⟨u, ⟨hu, ?_⟩, hEq⟩
      change f u ∈ ball x r
      rwa [hEq]
  have hμ : μ (ball x r) = hausdorffArea N (f '' B) := by
    rw [hArea, Measure.restrict_apply measurableSet_ball, ← himage]
  have hInner : range T ∩ ball (T p) (r / L) ⊆ T '' B := by
    rintro _ ⟨⟨u, rfl⟩, hu⟩
    have hrad : r / (L : ℝ) ≤ b := (div_le_self hr.1.le (show (1 : ℝ) ≤ L from hL.le)).trans hrb
    have huB : u ∈ ball p δ := hInverse (hBallU (ball_subset_ball hrad hu))
    have hdist : dist (f u) (f p) < r := (hChord u p huB (mem_ball_self hδ)).1.trans_lt
      (by simpa only [mul_comm] using (lt_div_iff₀ hLpos).mp (mem_ball.mp hu))
    exact ⟨u, ⟨huB, mem_ball.mpr (by simpa only [hfp] using hdist)⟩, rfl⟩
  have hOuter : T '' B ⊆ range T ∩ ball (T p) ((L : ℝ) * r) := by
    rintro _ ⟨u, ⟨hu, huf⟩, rfl⟩
    have hdist : dist (f u) (f p) < r := by simpa only [hfp] using (mem_ball.mp huf)
    exact ⟨⟨u, rfl⟩, mem_ball.mpr ((hChord u p hu (mem_ball_self hδ)).2.trans_lt
      (mul_lt_mul_of_pos_left hdist hLpos))⟩
  let c : ℝ≥0∞ := (L : ℝ≥0∞) ^ N
  have hc₀ : c ≠ 0 := pow_ne_zero N (ENNReal.coe_ne_zero.mpr (zero_lt_one.trans hL).ne')
  have hctop : c ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hUpper := hausdorffArea_image_le_of_dist_le N f T B L
    (fun u hu z hz => (hChord u z hu.1 hz.1).1)
  have hLower := hausdorffArea_image_le_of_dist_le N T f B L
    (fun u hu z hz => (hChord u z hu.1 hz.1).2)
  let V : ℝ≥0∞ := volume (ball (0 : Vec N) 1)
  let R : ℝ≥0∞ := ENNReal.ofReal r ^ N
  let Bvol := V * R
  have hV₀ : V ≠ 0 := (measure_ball_pos _ _ zero_lt_one).ne'
  have hD₀ : Bvol ≠ 0 := mul_ne_zero hV₀ (pow_ne_zero N (ENNReal.ofReal_pos.mpr hr.1).ne')
  have hDtop : Bvol ≠ ∞ := ENNReal.mul_ne_top measure_ball_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hOuterVol : hausdorffArea N (range T ∩ ball (T p) ((L : ℝ) * r)) = c * Bvol := by
    rw [hausdorffArea_range_inter_ball T hinj, volume_ball_scale _ (mul_pos hLpos hr.1),
      ENNReal.ofReal_mul hLpos.le, ENNReal.ofReal_coe_nnreal, mul_pow]
    dsimp only [c, Bvol, V, R]
    ac_rfl
  have hInnerVol : hausdorffArea N (range T ∩ ball (T p) (r / L)) = c⁻¹ * Bvol := by
    rw [hausdorffArea_range_inter_ball T hinj, volume_ball_scale _ (div_pos hr.1 hLpos),
      ENNReal.ofReal_div_of_pos hLpos, ENNReal.ofReal_coe_nnreal, div_eq_mul_inv, mul_pow]
    dsimp only [c, Bvol, V, R]
    rw [ENNReal.inv_pow]
    ac_rfl
  change (c ^ 2)⁻¹ ≤ μ (ball x r) / Bvol ∧ μ (ball x r) / Bvol ≤ c ^ 2
  constructor
  · apply (ENNReal.le_div_iff_mul_le (.inl hD₀) (.inl hDtop)).mpr
    have h := (measure_mono hInner).trans hLower
    rw [hInnerVol, ← hμ] at h
    calc
      _ = c⁻¹ * (c⁻¹ * Bvol) := by rw [ENNReal.inv_pow, pow_two, mul_assoc]
      _ ≤ c⁻¹ * (c * μ (ball x r)) := mul_le_mul_right h _
      _ = μ (ball x r) := ENNReal.inv_mul_cancel_left hc₀ hctop
  · apply (ENNReal.div_le_iff_le_mul (.inl hD₀) (.inl hDtop)).mpr
    calc
      _ = hausdorffArea N (f '' B) := hμ
      _ ≤ c * hausdorffArea N (T '' B) := hUpper
      _ ≤ c * hausdorffArea N (range T ∩ ball (T p) ((L : ℝ) * r)) :=
        mul_le_mul_right (measure_mono hOuter) _
      _ = c ^ 2 * Bvol := by rw [hOuterVol, pow_two, mul_assoc]

/-- A measure equal to normalized Hausdorff area on a set's regular locus has
area density one at every regular point of that set. -/
theorem hasAreaDensity_one_of_mem_regularSet_of_eq_regularArea
    {S : Set (Vec D)} {μ : Measure (Vec D)}
    (hArea : μ = (hausdorffArea N).restrict (regularSet N S))
    {x : Vec D} (hx : x ∈ regularSet N S) : HasAreaDensity N μ x 1 := by
  let g := fun L : ℝ≥0 => ((L : ℝ≥0∞) ^ N) ^ 2
  have hgcont : Continuous g :=
    (ENNReal.continuous_pow 2).comp ((ENNReal.continuous_pow N).comp ENNReal.continuous_coe)
  have hgWithin : Tendsto g (𝓝[>] (1 : ℝ≥0)) (𝓝 (g 1)) :=
    hgcont.continuousAt.continuousWithinAt
  have hg : Tendsto g (𝓝[>] (1 : ℝ≥0)) (𝓝 1) := by
    simpa only [g, ENNReal.coe_one, one_pow] using hgWithin
  have hgi : Tendsto (fun L => (g L)⁻¹) (𝓝[>] (1 : ℝ≥0)) (𝓝 1) := by
    simpa only [inv_one] using tendsto_inv_iff.2 hg
  have hGt : ∀ᶠ L : ℝ≥0 in 𝓝[>] 1, 1 < L := self_mem_nhdsWithin
  unfold HasAreaDensity
  rw [ENNReal.coe_one]
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨L, hL, haL⟩ := (hGt.and ((tendsto_order.1 hgi).1 a ha)).exists
    filter_upwards [eventually_areaRatio_bounds_of_regularArea hArea hx L hL] with r hr using haL.trans_le hr.1
  · intro a ha
    obtain ⟨L, hL, haL⟩ := (hGt.and ((tendsto_order.1 hg).2 a ha)).exists
    filter_upwards [eventually_areaRatio_bounds_of_regularArea hArea hx L hL] with r hr using hr.2.trans_lt haL

/-- A regular point of the multiplicity-one support has area density one. -/
theorem IsMultiplicityOneStationary.hasAreaDensity_one_of_mem_regularSet
    {M : VarifoldMeasure D} (hM : IsMultiplicityOneStationary N M)
    {x : Vec D} (hx : x ∈ regularSet N (weight M).support) :
    HasAreaDensity N (weight M) x 1 :=
  hasAreaDensity_one_of_mem_regularSet_of_eq_regularArea hM.weight_eq_regularArea hx

/-- When the model vertex has density strictly greater than one, each point
of its density stratum is singular. The model's density bound is independent
of the regular-point density calculation. -/
theorem IsMultiplicityOneStationary.not_mem_regularSet_of_mem_densityStratum
    {M model : VarifoldMeasure D} (hM : IsMultiplicityOneStationary N M)
    {θ₀ : ℝ≥0} (hmodel : HasAreaDensity N (weight model) 0 θ₀) (hθ₀ : 1 < θ₀)
    {x : Vec D} (hx : x ∈ densityStratum N M model) :
    x ∉ regularSet N (weight M).support := by
  intro hreg
  obtain ⟨_, θ, θ', hθ, hθ', hle⟩ := hx
  have hθeq : θ = 1 :=
    ENNReal.coe_inj.mp (tendsto_nhds_unique hθ (hM.hasAreaDensity_one_of_mem_regularSet hreg))
  have hθ'eq : θ' = θ₀ := ENNReal.coe_inj.mp (tendsto_nhds_unique hθ' hmodel)
  rw [hθeq, hθ'eq] at hle
  exact (not_le_of_gt hθ₀) hle

end Schauder.Analyticity
