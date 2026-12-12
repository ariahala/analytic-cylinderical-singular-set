import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge
import Schauder.Geometry.Link.Charts.LinkChartChristoffelSmooth

namespace Schauder

open scoped BigOperators ContDiff InnerProductSpace

noncomputable section

/-- Inverse metric entries are continuous at every point of the chart source. -/
private theorem continuousAt_inverse_linkChartMetric_entry
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (i : Fin A.count)
    {p : Vec l} (hp : p ∈ (A.param i).source) (a b : Fin l) :
    ContinuousAt (fun q => (linkChartMetric (A.param i) q)⁻¹ a b) p := by
  classical
  let x := A.param i
  let f : Vec l → Vec d := fun q => (x q).val
  have hf : ContDiffAt ℝ (1 : ℕ) f p :=
    (A.smooth_param i 1).contDiffAt (x.open_source.mem_nhds hp)
  have hD : ContDiffAt ℝ 0 (fderiv ℝ f) p := by
    apply hf.fderiv_right
    norm_num
  have hvec (j : Fin l) : ContDiffAt ℝ 0 (linkChartVector x j) p := by
    change ContDiffAt ℝ 0 (fun q => fderiv ℝ f q (EuclideanSpace.single j 1)) p
    exact hD.clm_apply contDiffAt_const
  let g := linkChartMetric x
  have hg (r s : Fin l) : ContDiffAt ℝ 0 (fun q => g q r s) p := by
    change ContDiffAt ℝ 0
      (fun q => ⟪linkChartVector x r q, linkChartVector x s q⟫_ℝ) p
    apply ContDiffAt.inner
    · exact hvec r
    · exact hvec s
  have hdet (M : Vec l → Matrix (Fin l) (Fin l) ℝ)
      (hM : ∀ r s, ContDiffAt ℝ 0 (fun q => M q r s) p) :
      ContDiffAt ℝ 0 (fun q => (M q).det) p := by
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    apply ContDiffAt.sum
    intro σ _
    apply contDiffAt_const.mul
    suffices hprod : ∀ t : Finset (Fin l),
        ContDiffAt ℝ 0 (fun q => ∏ j ∈ t, M q (σ j) j) p from hprod Finset.univ
    intro t
    induction t using Finset.induction_on with
    | empty =>
        simp only [Finset.prod_empty]
        exact contDiffAt_const
    | @insert j t hj ih =>
        simp only [Finset.prod_insert hj]
        exact (hM (σ j) j).mul ih
  have hdet_ne : (g p).det ≠ 0 := ne_of_gt (A.posDef_chartMetric hp).det_pos
  have hrecip : ContDiffAt ℝ 0 (fun q => ((g q).det)⁻¹) p :=
    (hdet g hg).inv hdet_ne
  have hadj : ContDiffAt ℝ 0 (fun q => (g q).adjugate a b) p := by
    simp only [Matrix.adjugate_apply]
    apply hdet
    intro u v
    first
    | simp only [Matrix.updateRow_apply]
    | simp only [Matrix.updateCol_apply]
    split <;> first | exact contDiffAt_const | exact hg u v
  have hinv : ContDiffAt ℝ 0 (fun q => (g q)⁻¹ a b) p := by
    simpa only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
      using hrecip.mul hadj
  exact hinv.continuousAt

/-- On a compact subset of a chart source the inverse metric controls the squared Euclidean norm of every covector. -/
theorem LinkAtlas.exists_pos_le_inverse_chartMetric_on_compact
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (i : Fin A.count)
    {K : Set (Vec l)} (hK : IsCompact K) (hsource : K ⊆ (A.param i).source) :
    ∃ c : ℝ, 0 < c ∧ ∀ p ∈ K, ∀ ξ : Vec l,
      c * ‖ξ‖ ^ 2 ≤
        ∑ a : Fin l, ∑ b : Fin l, ξ a * (linkChartMetric (A.param i) p)⁻¹ a b * ξ b := by
  classical
  let Q (z : Vec l × Vec l) : ℝ :=
    ∑ a : Fin l, ∑ b : Fin l, z.2 a * (linkChartMetric (A.param i) z.1)⁻¹ a b * z.2 b
  have hpos {p : Vec l} (hp : p ∈ K) {ξ : Vec l} (hξ : ξ ≠ 0) : 0 < Q (p, ξ) := by
    let v : Fin l → ℝ := fun a => ξ a
    have hv : v ≠ 0 := by
      intro hz
      apply hξ
      ext a
      exact congrFun hz a
    let M := (linkChartMetric (A.param i) p)⁻¹
    have hM : M.PosDef := (A.posDef_chartMetric (hsource hp)).inv
    let e : (Fin l →₀ ℝ) ≃ (Fin l → ℝ) := Finsupp.equivFunOnFinite
    let w : Fin l →₀ ℝ := e.symm v
    have hw_apply (a : Fin l) : w a = v a :=
      congrFun (e.apply_symm_apply v) a
    have hw : w ≠ 0 := by
      intro h
      apply hv
      funext a
      rw [← hw_apply a, h]
      rfl
    have hwq := hM.2 hw
    have hinner (a : Fin l) (r : ℝ) :
        (w.sum fun b s => star r * M a b * s) =
          ∑ b : Fin l, star r * M a b * v b := by
      rw [Finsupp.sum_fintype w (fun b s => star r * M a b * s)
        (fun _ => mul_zero _)]
      simp only [hw_apply]
    simp_rw [hinner] at hwq
    have houter := Finsupp.sum_fintype w
      (fun a r => ∑ b : Fin l, star r * M a b * v b)
      (by
        intro a
        simp only [star_zero, zero_mul, Finset.sum_const_zero])
    rw [houter] at hwq
    simpa only [Q, hw_apply, M, v, star_trivial] using hwq
  let S : Set (Vec l × Vec l) := K ×ˢ Metric.sphere (0 : Vec l) 1
  have hsphere : IsCompact (Metric.sphere (0 : Vec l) 1) := by
    first
    | exact isCompact_sphere _ _
    | exact Metric.isCompact_sphere _ _
  have hScompact : IsCompact S := hK.prod hsphere
  have hcoord (a : Fin l) : Continuous (fun ξ : Vec l => ξ a) := by
    first
    | exact (EuclideanSpace.proj a).continuous
    | exact PiLp.continuous_apply _ _ _
  have hsum (z : Vec l × Vec l) (F : Fin l → (Vec l × Vec l) → ℝ)
      (hF : ∀ a, ContinuousAt (F a) z) :
      ContinuousAt (fun w => ∑ a, F a w) z := by
    suffices hs : ∀ s : Finset (Fin l), ContinuousAt (fun w => ∑ a ∈ s, F a w) z
      from hs Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact continuousAt_const
    | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hF a).add ih
  have hQ : ContinuousOn Q S := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    apply hsum
    intro a
    apply hsum
    intro b
    have ha : ContinuousAt (fun w : Vec l × Vec l => w.2 a) z :=
      (hcoord a).continuousAt.comp continuous_snd.continuousAt
    have hb : ContinuousAt (fun w : Vec l × Vec l => w.2 b) z :=
      (hcoord b).continuousAt.comp continuous_snd.continuousAt
    have hab : ContinuousAt (fun w : Vec l × Vec l =>
        (linkChartMetric (A.param i) w.1)⁻¹ a b) z :=
      (continuousAt_inverse_linkChartMetric_entry A i (hsource hz.1) a b).comp
        continuous_fst.continuousAt
    exact (ha.mul hab).mul hb
  obtain ⟨c, hc, hcQ⟩ : ∃ c : ℝ, 0 < c ∧ ∀ z ∈ S, c ≤ Q z := by
    by_cases hS : S.Nonempty
    · obtain ⟨z, hz, hmin⟩ := hScompact.exists_isMinOn hS hQ
      have hnorm : ‖z.2‖ = 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using hz.2
      have hz₀ : z.2 ≠ 0 := by
        intro heq
        rw [heq, norm_zero] at hnorm
        exact zero_ne_one hnorm
      refine ⟨Q z, hpos hz.1 hz₀, ?_⟩
      intro w hw
      exact hmin hw
    · exact ⟨1, zero_lt_one, fun z hz => (hS ⟨z, hz⟩).elim⟩
  have hhom (p : Vec l) (r : ℝ) (ξ : Vec l) :
      Q (p, r • ξ) = r ^ 2 * Q (p, ξ) := by
    have hs (a : Fin l) : (r • ξ) a = r * ξ a := by
      change r • ξ a = r * ξ a
      exact smul_eq_mul _ _
    simp only [Q, hs, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  refine ⟨c, hc, ?_⟩
  intro p hp ξ
  change c * ‖ξ‖ ^ 2 ≤ Q (p, ξ)
  by_cases hξ : ξ = 0
  · subst ξ
    simp [Q]
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let η : Vec l := ‖ξ‖⁻¹ • ξ
  have hη : η ∈ Metric.sphere (0 : Vec l) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    dsimp only [η]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le),
      inv_mul_cancel₀ (ne_of_gt hn)]
  have hscale : ‖ξ‖ • η = ξ := by
    dsimp only [η]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hn), one_smul]
  calc
    c * ‖ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 * Q (p, η) := by
      rw [mul_comm c (‖ξ‖ ^ 2)]
      exact mul_le_mul_of_nonneg_left (hcQ (p, η) ⟨hp, hη⟩) (sq_nonneg _)
    _ = Q (p, ‖ξ‖ • η) := (hhom p ‖ξ‖ η).symm
    _ = Q (p, ξ) := congrArg (fun v => Q (p, v)) hscale

end

end Schauder
