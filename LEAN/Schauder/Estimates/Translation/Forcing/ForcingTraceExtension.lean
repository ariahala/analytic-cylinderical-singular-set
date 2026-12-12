import Schauder.Estimates.Translation.Forcing.ForcingTraceHolder

namespace Schauder

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

open Filter
open scoped ENNReal NNReal Topology

private theorem spine_norm_le_holder {n : ℕ} {α : ℝ≥0} {f : Point n → E}
    (hf : cylHolder α 1 f < ⊤) {y : Vec n} (hy : y ∈ Metric.ball (0 : Vec n) 1)
    {b : E} (hb : has_spine_value 1 f y b) :
    ‖b‖ ≤ (cylHolder α 1 f).toReal := by
  have hclosure : (0, y) ∈ closure (cylinder n 1) := by
    rw [cylinder, closure_prod_eq, closure_Ioo (ne_of_lt (zero_lt_one : (0 : ℝ) < 1))]
    exact ⟨⟨le_rfl, zero_le_one⟩, subset_closure hy⟩
  let : NeBot (𝓝[cylinder n 1] (0, y)) :=
    mem_closure_iff_nhdsWithin_neBot.mp hclosure
  have ht : Tendsto f (𝓝[cylinder n 1] (0, y)) (𝓝 b) := hb
  apply le_of_tendsto ht.norm
  have hmem : ∀ᶠ p in 𝓝[cylinder n 1] (0, y), p ∈ cylinder n 1 :=
    self_mem_nhdsWithin
  filter_upwards [hmem] with p hp
  have hsup : ENNReal.ofReal ‖f p‖ ≤ cylSup 1 f :=
    le_iSup (fun q : cylinder n 1 => ENNReal.ofReal ‖f q‖) ⟨p, hp⟩
  have hsum : cylSup 1 f ≤ cylHolder α 1 f := by
    unfold cylHolder
    exact le_add_of_nonneg_right zero_le
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
    ENNReal.toReal_mono hf.ne (hsup.trans hsum)

private theorem uniformContinuous_of_trace_bound {n : ℕ} {α : ℝ≥0}
    (h0 : 0 < α) {C : ℝ} {F : Metric.ball (0 : Vec n) 1 → E}
    (hF : ∀ x y, ‖F x - F y‖ ≤ C * ‖x.val - y.val‖ ^ (α : ℝ)) :
    UniformContinuous F := by
  have hα : 0 < (α : ℝ) := h0
  let ω : ℝ → ℝ := fun t => C * t ^ (α : ℝ)
  have hω₀ : ω 0 = 0 := by
    simp only [ω, Real.zero_rpow hα.ne', mul_zero]
  have hω : ContinuousAt ω 0 :=
    continuous_const.continuousAt.mul
      (continuous_id.continuousAt.rpow_const (Or.inr hα.le))
  refine Metric.uniformContinuous_iff.mpr ?_
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousAt_iff.mp hω ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x y hxy
  have hd : dist (dist x y) 0 < δ := by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  have hsmall' : dist (ω (dist x y)) (ω 0) < ε := @hsmall (dist x y) hd
  rw [hω₀, Real.dist_eq, sub_zero] at hsmall'
  have hbound : dist (F x) (F y) ≤ ω (dist x y) := by
    rw [dist_eq_norm (F x) (F y)]
    change ‖F x - F y‖ ≤ C * (dist x.val y.val) ^ (α : ℝ)
    rw [dist_eq_norm x.val y.val]
    exact hF x y
  exact hbound.trans_lt ((le_abs_self _).trans_lt hsmall')

/-- Extend Hölder data continuously to the closed ball with the same bounds. -/
theorem extend_trace_to_closed_ball {n : ℕ} {α : ℝ≥0}
    (h0 : 0 < α) {C : ℝ} {F : Metric.ball (0 : Vec n) 1 → E}
    (hnorm : ∀ y, ‖F y‖ ≤ C)
    (hholder : ∀ y z, ‖F y - F z‖ ≤ C * ‖y.val - z.val‖ ^ (α : ℝ)) :
    ∃ Gc : Metric.closedBall (0 : Vec n) 1 → E, Continuous Gc ∧
      (∀ y : Metric.ball (0 : Vec n) 1,
        Gc ⟨y.val, Metric.ball_subset_closedBall y.property⟩ = F y) ∧
      (∀ y, ‖Gc y‖ ≤ C) ∧
      ∀ y z, ‖Gc y - Gc z‖ ≤ C * ‖y.val - z.val‖ ^ (α : ℝ) := by
  let B := Metric.ball (0 : Vec n) 1
  let K := Metric.closedBall (0 : Vec n) 1
  have hBK : B ⊆ K := Metric.ball_subset_closedBall
  let e : B → K := Set.inclusion hBK
  have hd : DenseRange e := by
    apply (denseRange_inclusion_iff hBK).2
    rw [show closure B = K from closure_ball (0 : Vec n) one_ne_zero]
  have hi : IsUniformInducing e := (isUniformEmbedding_set_inclusion hBK).isUniformInducing
  have hu : UniformContinuous F := uniformContinuous_of_trace_bound h0 hholder
  let Gc : K → E := (hi.isDenseInducing hd).extend F
  have hGc : Continuous Gc := (uniformContinuous_uniformly_extend hi hd hu).continuous
  have hagree (y : B) : Gc (e y) = F y := uniformly_extend_of_ind hi hd hu y
  refine ⟨Gc, hGc, hagree, ?_, ?_⟩
  · intro y
    have hclosed : IsClosed {z : K | ‖Gc z‖ ≤ C} :=
      isClosed_le hGc.norm continuous_const
    have hbound (z : B) : ‖Gc (e z)‖ ≤ C := by
      rw [hagree z]
      exact hnorm z
    exact hd.induction_on y hclosed hbound
  · intro y z
    have hα : 0 ≤ (α : ℝ) := (show 0 < (α : ℝ) from h0).le
    have hdiff : Continuous (fun p : K × K => p.1.val - p.2.val) :=
      (continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)
    have hpow : Continuous (fun p : K × K => ‖p.1.val - p.2.val‖ ^ (α : ℝ)) := by
      rw [continuous_iff_continuousAt]
      intro p
      exact hdiff.norm.continuousAt.rpow_const (Or.inr hα)
    have hclosed : IsClosed {p : K × K |
        ‖Gc p.1 - Gc p.2‖ ≤ C * ‖p.1.val - p.2.val‖ ^ (α : ℝ)} :=
      isClosed_le ((hGc.comp continuous_fst).sub (hGc.comp continuous_snd)).norm
        (continuous_const.mul hpow)
    have hbound (u v : B) :
        ‖Gc (e u) - Gc (e v)‖ ≤ C * ‖(e u).val - (e v).val‖ ^ (α : ℝ) := by
      rw [hagree u, hagree v]
      exact hholder u v
    exact hd.induction_on₂ hclosed hbound y z

/-- The radial formula for the projection onto the unit ball satisfies the
Hilbert projection variational inequality. -/
private theorem exists_unit_ball_projection_point {n : ℕ} (x : Vec n) :
    ∃ p : Metric.closedBall (0 : Vec n) 1,
      ∀ w : Metric.closedBall (0 : Vec n) 1,
        inner ℝ (x - p.val) (w.val - p.val) ≤ 0 := by
  let K := Metric.closedBall (0 : Vec n) 1
  by_cases hx : x ∈ K
  · refine ⟨⟨x, hx⟩, ?_⟩
    intro w
    change inner ℝ (x - x) (w.val - x) ≤ 0
    rw [sub_self, inner_zero_left]
  · have hr : 1 < ‖x‖ := lt_of_not_ge fun h =>
      hx (by simpa only [K, Metric.mem_closedBall, dist_zero_right] using h)
    have hr₀ : 0 < ‖x‖ := zero_lt_one.trans hr
    let p : Vec n := ‖x‖⁻¹ • x
    have hp : ‖p‖ = 1 := by
      dsimp only [p]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr₀.le),
        inv_mul_cancel₀ hr₀.ne']
    have hpK : p ∈ K := by
      simpa only [K, Metric.mem_closedBall, dist_zero_right, hp] using
        (le_rfl : (1 : ℝ) ≤ 1)
    refine ⟨⟨p, hpK⟩, ?_⟩
    intro w
    change inner ℝ (x - p) (w.val - p) ≤ 0
    have hsub : x - p = (‖x‖ - 1) • p := by
      calc
        x - p = (1 - ‖x‖⁻¹) • x := by rw [sub_smul, one_smul]
        _ = (‖x‖ - 1) • p := by
          dsimp only [p]
          rw [smul_smul, sub_mul, mul_inv_cancel₀ hr₀.ne', one_mul]
    have hw : ‖w.val‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using w.property
    have hinner : inner ℝ p w.val ≤ 1 := by
      calc
        inner ℝ p w.val ≤ ‖p‖ * ‖w.val‖ := real_inner_le_norm _ _
        _ ≤ 1 := by rwa [hp, one_mul]
    have hself : inner ℝ p p = 1 := by
      rw [real_inner_self_eq_norm_sq, hp, one_pow]
    rw [hsub, real_inner_smul_left, inner_sub_right, hself]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr.le) (sub_nonpos.mpr hinner)

/-- The nearest-point projection gives a nonexpansive retraction to the closed ball. -/
theorem exists_nonexpansive_unit_ball_retraction (n : ℕ) :
    ∃ P : Vec n → Metric.closedBall (0 : Vec n) 1,
      (∀ x ∈ Metric.closedBall (0 : Vec n) 1, (P x).val = x) ∧
      ∀ x y, ‖(P x).val - (P y).val‖ ≤ ‖x - y‖ := by
  let P : Vec n → Metric.closedBall (0 : Vec n) 1 :=
    fun x => Classical.choose (exists_unit_ball_projection_point x)
  have hP (x : Vec n) (w : Metric.closedBall (0 : Vec n) 1) :
      inner ℝ (x - (P x).val) (w.val - (P x).val) ≤ 0 :=
    Classical.choose_spec (exists_unit_ball_projection_point x) w
  refine ⟨P, ?_, ?_⟩
  · intro x hx
    have h := hP x ⟨x, hx⟩
    change inner ℝ (x - (P x).val) (x - (P x).val) ≤ 0 at h
    rw [real_inner_self_eq_norm_sq] at h
    have hz : ‖x - (P x).val‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖x - (P x).val‖ :=
        lt_of_le_of_ne (norm_nonneg _) (fun heq => hne heq.symm)
      exact (not_lt_of_ge h) (pow_pos hpos 2)
    exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm
  · intro x y
    let p := (P x).val
    let q := (P y).val
    change ‖p - q‖ ≤ ‖x - y‖
    have hxp : inner ℝ (x - p) (q - p) ≤ 0 := hP x (P y)
    have hyq : inner ℝ (y - q) (p - q) ≤ 0 := hP y (P x)
    have hquad : ‖p - q‖ ^ 2 ≤ inner ℝ (x - y) (p - q) := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right] at hxp hyq ⊢
      linarith only [hxp, hyq]
    have hmul : ‖p - q‖ * ‖p - q‖ ≤ ‖x - y‖ * ‖p - q‖ := by
      rw [← pow_two]
      exact hquad.trans (real_inner_le_norm _ _)
    rcases (norm_nonneg (p - q)).eq_or_lt with hz | hpos
    · rw [← hz]
      exact norm_nonneg _
    · exact le_of_mul_le_mul_right hmul hpos

/-- The forcing trace extends to the whole tangential space with the same
supremum and Hölder bounds. -/
theorem exists_bounded_holder_forcing_extension {n : ℕ} {α : ℝ≥0} {f : Point n → E}
    (h0 : 0 < α) (h1 : α < 1) (hf : cylHolder α 1 f < ⊤) :
    ∃ G : Vec n → E,
      (∀ y ∈ Metric.ball (0 : Vec n) 1, has_spine_value 1 f y (G y)) ∧
      (∀ y, ‖G y‖ ≤ (cylHolder α 1 f).toReal) ∧
      ∀ y z, ‖G y - G z‖ ≤ (cylHolder α 1 f).toReal * ‖y - z‖ ^ (α : ℝ) := by
  obtain ⟨F, htrace, hholder⟩ := exists_holder_forcing_trace h0 h1 hf
  obtain ⟨Gc, _, hagree, hnorm, hGc⟩ :=
    extend_trace_to_closed_ball h0 (fun y => spine_norm_le_holder hf y.property (htrace y))
      hholder
  obtain ⟨P, hfix, hP⟩ := exists_nonexpansive_unit_ball_retraction n
  refine ⟨fun y => Gc (P y), ?_, fun y => hnorm (P y), ?_⟩
  · intro y hy
    have hyK := Metric.ball_subset_closedBall hy
    have heq : P y = ⟨y, hyK⟩ := Subtype.ext (hfix y hyK)
    change has_spine_value 1 f y (Gc (P y))
    rw [heq, hagree ⟨y, hy⟩]
    exact htrace ⟨y, hy⟩
  · intro y z
    have hα : 0 ≤ (α : ℝ) := (show 0 < (α : ℝ) from h0).le
    exact (hGc (P y) (P z)).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (hP y z) hα) ENNReal.toReal_nonneg)

/-- The bounded forcing extension satisfies the extended-distance Hölder bound. -/
theorem exists_bounded_holderWith_forcing_extension {n : ℕ} {α : ℝ≥0}
    {f : Point n → E} (h0 : 0 < α) (h1 : α < 1) (hf : cylHolder α 1 f < ⊤) :
    ∃ G : Vec n → E,
      (∀ y ∈ Metric.ball (0 : Vec n) 1, has_spine_value 1 f y (G y)) ∧
      (∀ y, ‖G y‖ ≤ (cylHolder α 1 f).toReal) ∧
      HolderWith (cylHolder α 1 f).toNNReal α G := by
  obtain ⟨G, htrace, hnorm, hholder⟩ := exists_bounded_holder_forcing_extension h0 h1 hf
  refine ⟨G, htrace, hnorm, ?_⟩
  intro y z
  simpa only [edist_dist, dist_eq_norm, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) α.coe_nonneg,
    ENNReal.ofReal_toReal hf.ne, ENNReal.coe_toNNReal hf.ne] using
    ENNReal.ofReal_le_ofReal (hholder y z)

end Schauder
