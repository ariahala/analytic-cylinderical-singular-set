import Schauder.Geometry.Link.Jets.LinkCompactChartJetFrameBound
import Schauder.Geometry.Link.Sobolev.LinkSobolevRestriction

namespace Schauder

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

noncomputable section

private theorem exists_localScalarLpMultiplier {l d : ℕ} {μ : Measure (Vec l)}
    (c : Vec l → ℝ) (hc : Measurable c) (D : ℝ) (hD : 0 ≤ D)
    (hbound : ∀ p, |c p| ≤ D) :
    ∃ M : Lp (Vec d) 2 μ →L[ℝ] Lp (Vec d) 2 μ,
      ‖M‖ ≤ D ∧ ∀ v : Lp (Vec d) 2 μ, ∀ᵐ p ∂μ, (M v) p = c p • v p := by
  let E := Lp (Vec d) 2 μ
  have hpoint (v : E) (p : Vec l) : ‖c p • v p‖ ≤ ‖D • v p‖ := by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hD]
    exact mul_le_mul_of_nonneg_right (hbound p) (norm_nonneg _)
  have hmem (v : E) : MemLp (fun p => c p • v p) 2 μ := by
    have hv : MemLp (fun p => D • v p) 2 μ := (Lp.memLp v).const_smul D
    exact hv.mono (hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable v))
      (Filter.Eventually.of_forall (hpoint v))
  let F (v : E) : E := (hmem v).toLp _
  have hF (v : E) : ∀ᵐ p ∂μ, F v p = c p • v p := (hmem v).coeFn_toLp
  let L : E →ₗ[ℝ] E :=
    { toFun := F
      map_add' := by
        intro v w
        apply Lp.ext
        filter_upwards [hF (v + w), hF v, hF w, Lp.coeFn_add v w,
          Lp.coeFn_add (F v) (F w)] with p hsum hv hw hadd haddF
        change F (v + w) p = (F v + F w) p
        change (v + w) p = v p + w p at hadd
        change (F v + F w) p = F v p + F w p at haddF
        rw [hsum, hadd, haddF, hv, hw, smul_add]
      map_smul' := by
        intro r v
        apply Lp.ext
        filter_upwards [hF (r • v), hF v, Lp.coeFn_smul r v,
          Lp.coeFn_smul r (F v)] with p hsmul hv hrv hrF
        change F (r • v) p = (r • F v) p
        change (r • v) p = r • v p at hrv
        change (r • F v) p = r • F v p at hrF
        rw [hsmul, hrv, hrF, hv]
        exact smul_comm (c p) r (v p) }
  have hnorm (v : E) : ‖L v‖ ≤ D * ‖v‖ := by
    have hle : ∀ᵐ p ∂μ, ‖F v p‖ ≤ ‖(D • v) p‖ := by
      filter_upwards [hF v, Lp.coeFn_smul D v] with p hp hd
      change (D • v) p = D • v p at hd
      rw [hp, hd]
      exact hpoint v p
    have hLp : eLpNorm (fun p => F v p) 2 μ ≤ eLpNorm (fun p => (D • v) p) 2 μ := by
      apply eLpNorm_mono_ae <;>
        first
        | exact Lp.aestronglyMeasurable (F v)
        | exact Lp.aestronglyMeasurable (D • v)
        | exact hle
        | filter_upwards [hle] with p hp
          simp only [enorm_eq_nnnorm, ENNReal.coe_le_coe]
          exact_mod_cast hp
    calc
      ‖L v‖ ≤ ‖D • v‖ :=
        ENNReal.toReal_mono (ne_of_lt (Lp.eLpNorm_lt_top (D • v))) hLp
      _ = D * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hD]
  refine ⟨L.mkContinuous D hnorm, ?_, fun v => hF v⟩
  apply LinearMap.mkContinuous_norm_le
  exact hD

/-- Reconstruct a weighted coordinate jet locally using the coefficient formula
of `LinkAtlas.linkChartJet_eq_sum_linkFrameJet`. For a represented smooth jet,
the formula gives the weighted coordinate jet on `K ∩ A.integrationCell i`
and zero almost everywhere outside that intersection. It asserts no
compatibility across cell boundaries or weak derivative identity on a cell. -/
theorem exists_localWeightedLinkCoordinateJetCLM {l d s j : ℕ}
    {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (hj : j ≤ s)
    (i : Fin A.count) (I : Fin j → Fin l)
    (K : Set (Vec l)) (hK : IsCompact K) (hKsource : K ⊆ (A.param i).source) :
    ∃ T : LinkSobolev A s →L[ℝ] Lp (Vec d) 2 (volume : Measure (Vec l)),
      ∀ u : LinkSobolev A s, ∀ᵐ p ∂(volume : Measure (Vec l)),
        (T u) p = K.indicator (fun x =>
          ∑ a : Fin j → Fin d,
            (∏ b : Fin j,
              ⟪linkChartVector (A.param i) (I b) x,
                (EuclideanSpace.single (a b) 1 : Vec d)⟫_ℝ) •
              (linkJetComponent A u j hj i a) x) p := by
  classical
  let μ : Measure (Vec l) := volume
  let E := Lp (Vec d) 2 μ
  let f (p : Vec l) := ((A.param i) p).val
  let q (a : Fin j → Fin d) (p : Vec l) : ℝ :=
    ∏ b : Fin j, ⟪linkChartVector (A.param i) (I b) p,
      (EuclideanSpace.single (a b) 1 : Vec d)⟫_ℝ
  let c (a : Fin j → Fin d) := K.indicator (q a)
  have hvec (v : Fin l) :
      ContinuousOn (fun p => linkChartVector (A.param i) v p) K := by
    intro p hp
    have hf : ContDiffAt ℝ 1 f p :=
      (A.smooth_param i 1).contDiffAt
        ((A.param i).open_source.mem_nhds (hKsource hp))
    have hD : ContinuousAt (fderiv ℝ f) p := by
      first
      | exact hf.continuousAt_fderiv (by norm_num)
      | exact hf.continuousAt_fderiv
      | exact (hf.fderiv_right (m := 0) (by norm_num)).continuousAt
    change ContinuousWithinAt
      (fun x => fderiv ℝ f x (EuclideanSpace.single v 1)) K p
    exact (hD.clm_apply continuousAt_const).continuousWithinAt
  have hq (a : Fin j → Fin d) : ContinuousOn (q a) K := by
    have hinner (b : Fin j) : ContinuousOn (fun p =>
        ⟪linkChartVector (A.param i) (I b) p,
          (EuclideanSpace.single (a b) 1 : Vec d)⟫_ℝ) K :=
      (hvec (I b)).inner continuousOn_const
    have hprod (S : Finset (Fin j)) : ContinuousOn (fun p =>
        ∏ b ∈ S, ⟪linkChartVector (A.param i) (I b) p,
          (EuclideanSpace.single (a b) 1 : Vec d)⟫_ℝ) K := by
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty]
        exact continuousOn_const
      | @insert b S hb ih =>
        simp only [Finset.prod_insert hb]
        exact (hinner b).mul ih
    exact hprod Finset.univ
  have hmult (a : Fin j → Fin d) :
      ∃ M : E →L[ℝ] E, ∀ v : E, ∀ᵐ p ∂μ, (M v) p = c a p • v p := by
    obtain ⟨D, hD⟩ : BddAbove ((fun p => ‖q a p‖) '' K) :=
      (hK.image_of_continuousOn (hq a).norm).bddAbove
    have hbound (p : Vec l) : |c a p| ≤ |D| := by
      by_cases hp : p ∈ K
      · change |K.indicator (q a) p| ≤ |D|
        rw [Set.indicator_of_mem hp, ← Real.norm_eq_abs]
        exact (hD (Set.mem_image_of_mem _ hp)).trans (le_abs_self D)
      · change |K.indicator (q a) p| ≤ |D|
        rw [Set.indicator_of_notMem hp, abs_zero]
        exact abs_nonneg D
    have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
    have hc : Measurable (c a) := by
      intro S hS
      have hqK : Measurable (fun x : K => q a x) :=
        (continuousOn_iff_continuous_restrict.mp (hq a)).measurable
      have hinter : MeasurableSet (K ∩ (q a) ⁻¹' S) := by
        have heq : (Subtype.val : K → Vec l) '' ((fun x : K => q a x) ⁻¹' S) =
            K ∩ (q a) ⁻¹' S := by
          ext p
          constructor
          · rintro ⟨x, hx, rfl⟩
            exact ⟨x.property, hx⟩
          · rintro ⟨hp, hpS⟩
            exact ⟨⟨p, hp⟩, hpS, rfl⟩
        rw [← heq]
        exact (MeasurableEmbedding.subtype_coe hKmeas).measurableSet_image' (hqK hS)
      by_cases hzero : (0 : ℝ) ∈ S
      · have heq : (c a) ⁻¹' S = (K ∩ (q a) ⁻¹' S) ∪ Kᶜ := by
          ext p
          by_cases hp : p ∈ K <;> simp [c, hp, hzero]
        rw [heq]
        exact hinter.union hKmeas.compl
      · have heq : (c a) ⁻¹' S = K ∩ (q a) ⁻¹' S := by
          ext p
          by_cases hp : p ∈ K <;> simp [c, hp, hzero]
        rw [heq]
        exact hinter
    obtain ⟨M, _, hM⟩ := exists_localScalarLpMultiplier (μ := μ) (d := d)
      (c a) hc |D| (abs_nonneg D) hbound
    exact ⟨M, hM⟩
  choose M hM using hmult
  let t (a : Fin j → Fin d) : LinkJetIndex A s :=
    ⟨⟨j, Nat.lt_succ_of_le hj⟩, (i, a)⟩
  let P (a : Fin j → Fin d) : LinkSobolev A s →L[ℝ] E :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : LinkJetIndex A s => E)
      (t a)).comp (linkSobolevSubspace A s).subtypeL
  let R (a : Fin j → Fin d) : LinkSobolev A s →L[ℝ] E := (M a).comp (P a)
  refine ⟨∑ a, R a, ?_⟩
  intro u
  have hR (a : Fin j → Fin d) : ∀ᵐ p ∂μ,
      (R a u) p = c a p • (linkJetComponent A u j hj i a) p :=
    hM a (P a u)
  have hsum (S : Finset (Fin j → Fin d)) : ∀ᵐ p ∂μ,
      (∑ a ∈ S, R a u) p = ∑ a ∈ S, c a p • (linkJetComponent A u j hj i a) p := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero (E := Vec d) (p := 2) (μ := μ)] with p hp
      exact hp
    | @insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (R a u) (∑ b ∈ S, R b u), hR a, ih] with p hp hpa hpS
      calc
        _ = (R a u) p + (∑ b ∈ S, R b u) p := hp
        _ = _ := congrArg₂ (· + ·) hpa hpS
  simp only [ContinuousLinearMap.sum_apply]
  filter_upwards [hsum Finset.univ] with p hp
  rw [hp]
  change (∑ a, c a p • (linkJetComponent A u j hj i a) p) =
    K.indicator (fun x => ∑ a, q a x • (linkJetComponent A u j hj i a) x) p
  by_cases hpK : p ∈ K
  · simp only [c, Set.indicator_of_mem hpK]
  · simp only [c, Set.indicator_of_notMem hpK, zero_smul, Finset.sum_const_zero]

end

end Schauder
