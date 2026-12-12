import Schauder.Estimates.Translation.Forcing.ForcingSpineLimit

namespace Schauder

open Filter
open scoped BigOperators ENNReal NNReal Topology

/-- The cylinder Hölder norm controls the difference between two interior values. -/
theorem norm_sub_le_cylHolder_mul_on {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {α : ℝ≥0} {R : ℝ} {f : Point n → E} (hf : cylHolder α R f < ⊤)
    {p q : Point n} (hp : p ∈ cylinder n R) (hq : q ∈ cylinder n R) :
    ‖f p - f q‖ ≤ (cylHolder α R f).toReal * (jointDist p q) ^ (α : ℝ) := by
  by_cases hpq : p = q
  · subst q
    rw [sub_self, norm_zero]
    exact mul_nonneg ENNReal.toReal_nonneg
      (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) _)
  · have hdist : 0 < jointDist p q := by
      unfold jointDist
      by_cases hrad : p.1 = q.1
      · have htan : p.2 ≠ q.2 := fun h => hpq (Prod.ext hrad h)
        exact add_pos_of_nonneg_of_pos (abs_nonneg _)
          (norm_pos_iff.mpr (sub_ne_zero.mpr htan))
      · exact add_pos_of_pos_of_nonneg (abs_pos.mpr (sub_ne_zero.mpr hrad))
          (norm_nonneg _)
    have hpow : 0 < (jointDist p q) ^ (α : ℝ) := Real.rpow_pos_of_pos hdist _
    let P : cylinder n R := ⟨p, hp⟩
    let Q : cylinder n R := ⟨q, hq⟩
    have hPQ : P ≠ Q := fun h => hpq (congrArg Subtype.val h)
    have hbound :
        ENNReal.ofReal (‖f p - f q‖ / (jointDist p q) ^ (α : ℝ)) ≤
          cylHolder α R f := by
      calc
        ENNReal.ofReal (‖f p - f q‖ / (jointDist p q) ^ (α : ℝ)) ≤
            (⨆ x : cylinder n R, ⨆ y : cylinder n R, ⨆ (_ : x ≠ y),
              ENNReal.ofReal
                (‖f x - f y‖ / (jointDist x.val y.val) ^ (α : ℝ))) :=
          le_iSup_of_le P (le_iSup_of_le Q (le_iSup_of_le hPQ le_rfl))
        _ ≤ cylHolder α R f := by
          unfold cylHolder
          exact le_add_of_nonneg_left zero_le
    have hreal := ENNReal.toReal_mono (ne_of_lt hf) hbound
    rw [ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) hpow.le)] at hreal
    exact (div_le_iff₀ hpow).mp hreal

private theorem jointDist_le_two_mul_prod_dist {n : ℕ} (p q : Point n) :
    jointDist p q ≤ 2 * dist p q := by
  have hrad : |p.1 - q.1| ≤ dist p q := by
    rw [← Real.dist_eq, Prod.dist_eq]
    exact le_max_left _ _
  have htan : ‖p.2 - q.2‖ ≤ dist p q := by
    rw [← dist_eq_norm, Prod.dist_eq]
    exact le_max_right _ _
  calc
    jointDist p q ≤ dist p q + dist p q := add_le_add hrad htan
    _ = 2 * dist p q := (two_mul _).symm

/-- A finite cylinder Hölder norm with positive exponent gives uniform continuity. -/
theorem uniformContinuousOn_of_cylHolder {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {α : ℝ≥0} {R : ℝ} {f : Point n → E} (hα : 0 < α)
    (hf : cylHolder α R f < ⊤) : UniformContinuousOn f (cylinder n R) := by
  have hαreal : 0 < (α : ℝ) := hα
  let ω : ℝ → ℝ := fun t => (cylHolder α R f).toReal * (2 * t) ^ (α : ℝ)
  have hω₀ : ω 0 = 0 := by
    simp only [ω, mul_zero, Real.zero_rpow hαreal.ne']
  have hω : ContinuousAt ω 0 := by
    have hbase : ContinuousAt (fun t : ℝ => 2 * t) 0 :=
      continuous_const.continuousAt.mul continuous_id.continuousAt
    exact continuous_const.continuousAt.mul (hbase.rpow_const (Or.inr hαreal.le))
  refine Metric.uniformContinuousOn_iff.mpr ?_
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousAt_iff.mp hω ε hε
  refine ⟨δ, hδ, ?_⟩
  intro p hp q hq hpq
  have hd : dist (dist p q) 0 < δ := by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  have hωpq : dist (ω (dist p q)) (ω 0) < ε := @hsmall (dist p q) hd
  rw [hω₀, Real.dist_eq, sub_zero] at hωpq
  calc
    dist (f p) (f q) = ‖f p - f q‖ := dist_eq_norm _ _
    _ ≤ (cylHolder α R f).toReal * (jointDist p q) ^ (α : ℝ) :=
      norm_sub_le_cylHolder_mul_on hf hp hq
    _ ≤ ω (dist p q) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (add_nonneg (abs_nonneg _) (norm_nonneg _))
          (jointDist_le_two_mul_prod_dist p q) hαreal.le)
        ENNReal.toReal_nonneg
    _ ≤ |ω (dist p q)| := le_abs_self _
    _ < ε := hωpq

/-- A finite cylinder Hölder norm gives a joint interior limit at each spine point
over the open ball when the exponent is positive and the target is complete. -/
theorem exists_spine_value_of_cylHolder {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [CompleteSpace E] {α : ℝ≥0} {R : ℝ}
    {f : Point n → E} (hα : 0 < α) (hR : 0 < R) (hf : cylHolder α R f < ⊤)
    {y : Vec n} (hy : y ∈ Metric.ball (0 : Vec n) R) :
    ∃ b : E, has_spine_value R f y b := by
  have hu := uniformContinuousOn_of_cylHolder hα hf
  have hclosure : (0, y) ∈ closure (cylinder n R) := by
    rw [cylinder, closure_prod_eq, closure_Ioo (ne_of_lt hR)]
    exact ⟨⟨le_rfl, hR.le⟩, subset_closure hy⟩
  have hne : NeBot (𝓝[cylinder n R] (0, y)) :=
    mem_closure_iff_nhdsWithin_neBot.mp hclosure
  have hcAmbient : Cauchy (𝓝 ((0, y) : Point n)) := cauchy_nhds
  have hc : Cauchy (𝓝[cylinder n R] (0, y)) := by
    apply hcAmbient.mono <;>
      first | exact nhdsWithin_le_nhds | exact hne
  have hle : 𝓝[cylinder n R] (0, y) ≤ 𝓟 (cylinder n R) := by
    unfold nhdsWithin
    exact inf_le_right
  have hmap : Cauchy (map f (𝓝[cylinder n R] (0, y))) := by
    apply Cauchy.map_of_le <;> assumption
  exact cauchy_map_iff_exists_tendsto.mp hmap

/-- Reconstruct a continuous linear derivative from its coordinate values. -/
noncomputable def gradientToFDeriv (n : ℕ) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    PiLp 2 (fun _ : Fin (n + 1) => E) →L[ℝ] (Point n →L[ℝ] E) :=
  (ContinuousLinearMap.smulRightL ℝ (Point n) E
    (ContinuousLinearMap.fst ℝ ℝ (Vec n))).comp
      (PiLp.proj 2 (fun _ : Fin (n + 1) => E) 0) +
    ∑ i : Fin n,
      (ContinuousLinearMap.smulRightL ℝ (Point n) E
        ((PiLp.proj 2 (fun _ : Fin n => ℝ) i).comp
          (ContinuousLinearMap.snd ℝ ℝ (Vec n)))).comp
        (PiLp.proj 2 (fun _ : Fin (n + 1) => E) i.succ)

/-- The reconstructed map acts by the radial and tangential coordinate sum. -/
theorem gradientToFDeriv_apply (n : ℕ) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (G : PiLp 2 (fun _ : Fin (n + 1) => E)) (p : Point n) :
    gradientToFDeriv n E G p = p.1 • G 0 + ∑ i : Fin n, p.2 i • G i.succ := by
  unfold gradientToFDeriv
  conv_lhs => simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply]
  rfl

/-- Reconstructing the coordinate values of `fderiv` recovers `fderiv` itself. -/
theorem gradientToFDeriv_cylGradient {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (z : Point n → E) (p : Point n) :
    gradientToFDeriv n E (cylGradient z p) = fderiv ℝ z p := by
  apply ContinuousLinearMap.ext
  intro p'
  have hcoords : p' = p'.1 • radialDir n + ∑ i : Fin n, p'.2 i • tangentDir i := by
    apply Prod.ext
    · change p'.1 = p'.1 * 1 +
        ContinuousLinearMap.fst ℝ ℝ (Vec n) (∑ i : Fin n, p'.2 i • tangentDir i)
      rw [map_sum]
      change p'.1 = p'.1 * 1 + ∑ i : Fin n, p'.2 i * 0
      simp only [mul_one, mul_zero, Finset.sum_const_zero, add_zero]
    · change p'.2 = p'.1 • (0 : Vec n) +
        ContinuousLinearMap.snd ℝ ℝ (Vec n) (∑ i : Fin n, p'.2 i • tangentDir i)
      rw [map_sum]
      change p'.2 = p'.1 • (0 : Vec n) + ∑ i : Fin n, p'.2 i • EuclideanSpace.single i 1
      simpa only [smul_zero, zero_add, EuclideanSpace.basisFun_repr,
        EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr p'.2).symm
  rw [gradientToFDeriv_apply]
  change p'.1 • fderiv ℝ z p (radialDir n) +
    ∑ i : Fin n, p'.2 i • fderiv ℝ z p (tangentDir i) = fderiv ℝ z p p'
  calc
    _ = fderiv ℝ z p (p'.1 • radialDir n + ∑ i : Fin n, p'.2 i • tangentDir i) := by
      simp only [map_add, map_sum, map_smul]
    _ = fderiv ℝ z p p' := congrArg (fderiv ℝ z p) hcoords.symm

end Schauder
