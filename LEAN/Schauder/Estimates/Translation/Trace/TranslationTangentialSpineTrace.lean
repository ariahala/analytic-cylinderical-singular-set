import Schauder.Estimates.Translation.Trace.GradientSpineTrace

namespace Schauder

open Filter
open scoped ENNReal NNReal Topology

/-- `P42.trace.tangential`: the joint gradient estimate gives a `C¹` spine
trace with Hölder tangential derivative.

In `Schauder/GradientSpineTrace.lean`, the interior difference bound is
`norm_sub_le_cylHolder_mul_on` (lines 9–43), and the joint gradient-limit
predecessor is `exists_spine_value_of_cylHolder` (lines 92–111).
The derivative reconstruction is `gradientToFDeriv` (lines 114–124), with
identification `gradientToFDeriv_cylGradient` (lines 135–160).
This consumer assumes the joint gradient estimate; it does not establish
either PDE bridge. -/
theorem translation_spine_trace_c1_holder_of_gradient
    {k n m : ℕ} {α : ℝ≥0} (hα : 0 < α) (_hα₁ : α < 1)
    {z : Point n → Vec (k + m)} (hz : ContDiffOn ℝ 2 z (cylinder n 1))
    (hg : cylHolder α (1 / 2) (cylGradient z) < ⊤) :
    let R : ℝ := 1 / 2
    let B : Set (Vec n) := Metric.ball 0 R
    ∃ t : Vec n → Vec (k + m),
      (∀ y ∈ B, has_spine_value R z y (t y)) ∧ ContDiffOn ℝ 1 t B ∧
        ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ t) B := by
  classical
  intro R B
  let I : Set ℝ := Set.Ioo 0 R
  let U : Set (Point n) := cylinder n R
  let g := cylGradient z
  let H : ℝ := (cylHolder α R g).toReal
  let M := gradientToFDeriv n (Vec (k + m))
  let J : Vec n →L[ℝ] Point n := ContinuousLinearMap.inr ℝ ℝ (Vec n)
  let T : PiLp 2 (fun _ : Fin (n + 1) => Vec (k + m)) →L[ℝ]
      (Vec n →L[ℝ] Vec (k + m)) :=
    ((ContinuousLinearMap.compL ℝ (Vec n) (Point n) (Vec (k + m))).flip J).comp M
  let A : ℝ := ‖T‖ * H
  have hA : 0 ≤ A := mul_nonneg (norm_nonneg T) ENNReal.toReal_nonneg
  have hαr : 0 < (α : ℝ) := hα
  have hR : 0 < R := by norm_num [R]
  have hR₁ : R ≤ 1 := by norm_num [R]
  have hB : IsOpen B := Metric.isOpen_ball
  have hBc : Convex ℝ B := convex_ball _ _
  have hUc : Convex ℝ U := (convex_Ioo _ _).prod hBc
  have hU₁ : U ⊆ cylinder n 1 := by
    rintro ⟨r, w⟩ ⟨hr, hw⟩
    exact ⟨⟨hr.1, hr.2.trans_le hR₁⟩,
      Metric.mem_ball.mpr ((Metric.mem_ball.mp hw).trans_le hR₁)⟩
  have hDz (p : Point n) (hp : p ∈ U) :
      HasFDerivAt z (fderiv ℝ z p) p := by
    have hopen : IsOpen (cylinder n 1) := isOpen_Ioo.prod Metric.isOpen_ball
    exact ((hz.differentiableOn (by norm_num) p (hU₁ hp)).differentiableAt
      (hopen.mem_nhds (hU₁ hp))).hasFDerivAt
  have hM (p : Point n) : M (g p) = fderiv ℝ z p :=
    gradientToFDeriv_cylGradient z p
  have hpow (a : ℝ) : ContinuousAt (fun x : ℝ => x ^ (α : ℝ)) a :=
    continuousAt_id.rpow_const (Or.inr hαr.le)

  let F : Filter ℝ := 𝓝[I] 0
  haveI : NeBot F := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    change (0 : ℝ) ∈ closure (Set.Ioo 0 R)
    rw [closure_Ioo (ne_of_lt hR)]
    exact ⟨le_rfl, hR.le⟩
  have hI : ∀ᶠ r in F, r ∈ I := self_mem_nhdsWithin
  have h₀ : Tendsto (fun r : ℝ => r) F (𝓝 0) := nhdsWithin_le_nhds

  -- Compare the gradient with its value at (R / 2, y). Use the resulting
  -- derivative bound first on the ray and then to control sideways approach.
  have hzJoint (y : Vec n) (hy : y ∈ B) :
      ∃ b, has_spine_value R z y b := by
    let p₀ : Point n := (R / 2, y)
    have hp₀ : p₀ ∈ U := ⟨⟨by dsimp [p₀]; linarith, by dsimp [p₀]; linarith⟩, hy⟩
    let C : ℝ := ‖M‖ * (‖g p₀‖ + H * (3 * R) ^ (α : ℝ))
    have hC : 0 ≤ C := mul_nonneg (norm_nonneg M)
      (add_nonneg (norm_nonneg _) (mul_nonneg ENNReal.toReal_nonneg
        (Real.rpow_nonneg (by positivity) _)))
    have hbound (p : Point n) (hp : p ∈ U) : ‖fderiv ℝ z p‖ ≤ C := by
      have hpProd : p.1 ∈ I ∧ p.2 ∈ B := hp
      have hpI : 0 < p.1 ∧ p.1 < R := hpProd.1
      have hpB : p.2 ∈ B := hpProd.2
      have hr : |p.1 - R / 2| ≤ R := by
        refine abs_le.mpr ⟨?_, ?_⟩
        · calc
            -R ≤ -(R / 2) := neg_le_neg (half_le_self hR.le)
            _ = 0 - R / 2 := (zero_sub _).symm
            _ ≤ p.1 - R / 2 := sub_le_sub hpI.1.le le_rfl
        · exact (sub_le_self _ (half_pos hR).le).trans hpI.2.le
      have hw : ‖p.2 - y‖ ≤ 2 * R := by
        have hpR : ‖p.2‖ < R := by
          simpa only [dist_zero_right] using Metric.mem_ball.mp hpB
        have hyR : ‖y‖ < R := by
          simpa only [dist_zero_right] using Metric.mem_ball.mp hy
        exact (norm_sub_le _ _).trans (by linarith)
      have hd : jointDist p p₀ ≤ 3 * R := by
        calc
          jointDist p p₀ = |p.1 - R / 2| + ‖p.2 - y‖ := rfl
          _ ≤ R + 2 * R := add_le_add hr hw
          _ = 3 * R := by ring
      have hgdiff : ‖g p - g p₀‖ ≤ H * (3 * R) ^ (α : ℝ) :=
        (norm_sub_le_cylHolder_mul_on hg hp hp₀).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (add_nonneg (abs_nonneg _) (norm_nonneg _)) hd hαr.le)
            ENNReal.toReal_nonneg)
      have hgp : ‖g p‖ ≤ ‖g p₀‖ + H * (3 * R) ^ (α : ℝ) := by
        calc
          ‖g p‖ = ‖g p - g p₀ + g p₀‖ := by rw [sub_add_cancel]
          _ ≤ ‖g p - g p₀‖ + ‖g p₀‖ := norm_add_le _ _
          _ ≤ _ := by linarith
      rw [← hM]
      exact (M.le_opNorm _).trans (mul_le_mul_of_nonneg_left hgp (norm_nonneg M))
    let Jr : ℝ →L[ℝ] Point n := ContinuousLinearMap.inl ℝ ℝ (Vec n)
    let D : ℝ → (ℝ →L[ℝ] Vec (k + m)) :=
      fun r => (fderiv ℝ z (r, y)).comp Jr
    let Cr : ℝ := C * ‖Jr‖
    have hCr : 0 ≤ Cr := mul_nonneg hC (norm_nonneg Jr)
    have hDr (r : ℝ) (hr : r ∈ I) :
        HasFDerivAt (fun s : ℝ => z (s, y)) (D r) r := by
      have hj : HasFDerivAt Jr Jr r := Jr.hasFDerivAt
      have hpair : HasFDerivAt (fun s : ℝ => (s, y)) Jr r := by
        simpa [Jr] using hj.const_add ((0, y) : Point n)
      exact (hDz (r, y) ⟨hr, hy⟩).comp r hpair
    have hDrBound (r : ℝ) (hr : r ∈ I) : ‖D r‖ ≤ Cr :=
      (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ z (r, y)) Jr).trans
        (mul_le_mul_of_nonneg_right (hbound (r, y) ⟨hr, hy⟩) (norm_nonneg Jr))
    have hu : UniformContinuousOn (fun r : ℝ => z (r, y)) I := by
      refine Metric.uniformContinuousOn_iff.mpr ?_
      intro ε hε
      have hCr₁ : 0 < Cr + 1 := add_pos_of_nonneg_of_pos hCr zero_lt_one
      refine ⟨ε / (Cr + 1), div_pos hε hCr₁, ?_⟩
      intro r hr s hs hrs
      have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun w hw => (hDr w hw).hasFDerivWithinAt) hDrBound (convex_Ioo 0 R) hs hr
      calc
        dist (z (r, y)) (z (s, y)) ≤ Cr * dist r s := by
          simpa only [dist_eq_norm] using hmv
        _ ≤ dist r s * (Cr + 1) := by
          rw [mul_comm Cr]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) dist_nonneg
        _ < ε := (lt_div_iff₀ hCr₁).mp hrs
    have hcAmbient : Cauchy (𝓝 (0 : ℝ)) := cauchy_nhds
    have hc : Cauchy F := by
      apply hcAmbient.mono <;> first | exact nhdsWithin_le_nhds | infer_instance
    have hle : F ≤ 𝓟 I := inf_le_right
    have hmap : Cauchy (map (fun r : ℝ => z (r, y)) F) := by
      apply Cauchy.map_of_le <;> assumption
    obtain ⟨b, hb⟩ := cauchy_map_iff_exists_tendsto.mp hmap
    refine ⟨b, ?_⟩
    change Tendsto z (𝓝[U] (0, y)) (𝓝 b)
    have hUev : ∀ᶠ p in 𝓝[U] (0, y), p ∈ U := self_mem_nhdsWithin
    have hfst : Tendsto (fun p : Point n => p.1) (𝓝[U] (0, y)) F := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact (continuous_fst.continuousAt :
          ContinuousAt (fun p : Point n => p.1) (0, y)).tendsto.mono_left
            nhdsWithin_le_nhds
      · exact hUev.mono fun p hp => (show p.1 ∈ I ∧ p.2 ∈ B from hp).1
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    have hhalf : 0 < ε / 2 := half_pos hε
    have hC₁ : 0 < C + 1 := add_pos_of_nonneg_of_pos hC zero_lt_one
    have hnear : ∀ᶠ p in 𝓝[U] (0, y),
        dist p (0, y) < (ε / 2) / (C + 1) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (div_pos hhalf hC₁))
    have hray : ∀ᶠ p in 𝓝[U] (0, y), dist (z (p.1, y)) b < ε / 2 :=
      Metric.tendsto_nhds.mp (hb.comp hfst) (ε / 2) hhalf
    filter_upwards [hUev, hnear, hray] with p hp hpnear hpray
    have hpr : (p.1, y) ∈ U :=
      ⟨(show p.1 ∈ I ∧ p.2 ∈ B from hp).1, hy⟩
    have hdist : dist p (p.1, y) ≤ dist p (0, y) := by
      simp only [Prod.dist_eq, dist_self]
      exact max_le_max dist_nonneg le_rfl
    have hside : dist (z p) (z (p.1, y)) < ε / 2 := by
      have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun w hw => (hDz w hw).hasFDerivWithinAt) hbound hUc hpr hp
      calc
        dist (z p) (z (p.1, y)) ≤ C * dist p (p.1, y) := by
          simpa only [dist_eq_norm] using hmv
        _ ≤ C * dist p (0, y) := mul_le_mul_of_nonneg_left hdist hC
        _ ≤ dist p (0, y) * (C + 1) := by
          rw [mul_comm C]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) dist_nonneg
        _ < ε / 2 := (lt_div_iff₀ hC₁).mp hpnear
    exact (dist_triangle (z p) (z (p.1, y)) b).trans_lt (by linarith only [hside, hpray])

  have hgJoint (y : Vec n) (hy : y ∈ B) :=
    exists_spine_value_of_cylHolder hα hR hg hy
  let t : Vec n → Vec (k + m) :=
    fun y => if hy : y ∈ B then Classical.choose (hzJoint y hy) else 0
  let G : Vec n → PiLp 2 (fun _ : Fin (n + 1) => Vec (k + m)) :=
    fun y => if hy : y ∈ B then Classical.choose (hgJoint y hy) else 0
  let L : Vec n → (Vec n →L[ℝ] Vec (k + m)) := fun y => T (G y)
  have ht (y : Vec n) (hy : y ∈ B) : has_spine_value R z y (t y) := by
    simpa only [t, dif_pos hy] using Classical.choose_spec (hzJoint y hy)
  have hG (y : Vec n) (hy : y ∈ B) : has_spine_value R g y (G y) := by
    simpa only [G, dif_pos hy] using Classical.choose_spec (hgJoint y hy)

  have hRay (y : Vec n) (hy : y ∈ B) :
      Tendsto (fun r : ℝ => (r, y)) F (𝓝[U] (0, y)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨h₀.prodMk_nhds tendsto_const_nhds, hI.mono fun _ hr => ⟨hr, hy⟩⟩
  have htRay (y : Vec n) (hy : y ∈ B) :
      Tendsto (fun r : ℝ => z (r, y)) F (𝓝 (t y)) := by
    have hh : Tendsto z (𝓝[U] (0, y)) (𝓝 (t y)) := ht y hy
    exact hh.comp (hRay y hy)
  have hLRay (y : Vec n) (hy : y ∈ B) :
      Tendsto (fun r : ℝ => T (g (r, y))) F (𝓝 (L y)) := by
    have hh : Tendsto g (𝓝[U] (0, y)) (𝓝 (G y)) := hG y hy
    exact T.continuous.continuousAt.tendsto.comp (hh.comp (hRay y hy))
  have hSlice (r : ℝ) (hr : r ∈ I) (w : Vec n) (hw : w ∈ B) :
      HasFDerivAt (fun v : Vec n => z (r, v)) (T (g (r, w))) w := by
    have hJ : HasFDerivAt (fun v : Vec n => (r, v)) J w := by
      have hj : HasFDerivAt J J w := J.hasFDerivAt
      simpa [J] using hj.const_add ((r, 0) : Point n)
    change HasFDerivAt (fun v : Vec n => z (r, v)) ((M (g (r, w))).comp J) w
    rw [hM]
    exact (hDz (r, w) ⟨hr, hw⟩).comp w hJ

  have hCompare (p q : Point n) (hp : p ∈ U) (hq : q ∈ U) :
      ‖T (g p) - T (g q)‖ ≤ A * jointDist p q ^ (α : ℝ) := by
    rw [← map_sub]
    calc
      ‖T (g p - g q)‖ ≤ ‖T‖ * ‖g p - g q‖ := T.le_opNorm _
      _ ≤ ‖T‖ * (H * jointDist p q ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left (norm_sub_le_cylHolder_mul_on hg hp hq) (norm_nonneg T)
      _ = _ := (mul_assoc _ _ _).symm
  have hMixed (r : ℝ) (hr : r ∈ I) (w y : Vec n) (hw : w ∈ B) (hy : y ∈ B) :
      ‖T (g (r, w)) - L y‖ ≤ A * (r + ‖w - y‖) ^ (α : ℝ) := by
    have hs₀ : Tendsto (fun s : ℝ => r + s + ‖w - y‖) F (𝓝 (r + ‖w - y‖)) := by
      simpa only [add_zero] using (tendsto_const_nhds.add h₀).add
        (tendsto_const_nhds (x := ‖w - y‖))
    refine le_of_tendsto_of_tendsto
      ((tendsto_const_nhds.sub (hLRay y hy)).norm)
      (tendsto_const_nhds.mul ((hpow _).tendsto.comp hs₀)) ?_
    filter_upwards [hI] with s hs
    have hr₀ : 0 ≤ r := hr.1.le
    have hs₀' : 0 ≤ s := hs.1.le
    have habs : |r - s| ≤ r + s :=
      abs_le.mpr ⟨by linarith only [hr₀], by linarith only [hs₀']⟩
    have hd : jointDist (r, w) (s, y) ≤ r + s + ‖w - y‖ := by
      change |r - s| + ‖w - y‖ ≤ r + s + ‖w - y‖
      exact add_le_add habs le_rfl
    have hd₀ : 0 ≤ jointDist (r, w) (s, y) := by
      change 0 ≤ |r - s| + ‖w - y‖
      exact add_nonneg (abs_nonneg _) (norm_nonneg _)
    exact (hCompare (r, w) (s, y) ⟨hr, hw⟩ ⟨hs, hy⟩).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd₀ hd hαr.le) hA)
  have hLbound (w y : Vec n) (hw : w ∈ B) (hy : y ∈ B) :
      ‖L w - L y‖ ≤ A * ‖w - y‖ ^ (α : ℝ) := by
    refine le_of_tendsto_of_tendsto ((hLRay w hw).sub (hLRay y hy)).norm
      tendsto_const_nhds ?_
    filter_upwards [hI] with r hr
    have hd : jointDist (r, w) (r, y) = ‖w - y‖ := by
      change |r - r| + ‖w - y‖ = ‖w - y‖
      rw [sub_self, abs_zero, zero_add]
    simpa only [hd] using hCompare (r, w) (r, y) ⟨hr, hw⟩ ⟨hr, hy⟩

  have hRem (y q : Vec n) (hy : y ∈ B) (hq : q ∈ B) :
      ‖t q - t y - L y (q - y)‖ ≤ A * ‖q - y‖ ^ (α : ℝ) * ‖q - y‖ := by
    let S := segment ℝ y q
    have hS : Convex ℝ S := convex_segment _ _
    have hyS : y ∈ S := left_mem_segment ℝ y q
    have hqS : q ∈ S := right_mem_segment ℝ y q
    have hSB : S ⊆ B := hBc.segment_subset hy hq
    have hSD : S ⊆ Metric.closedBall y ‖q - y‖ :=
      (convex_closedBall y ‖q - y‖).segment_subset
        (Metric.mem_closedBall.mpr (by simpa only [dist_self] using norm_nonneg (q - y)))
        (Metric.mem_closedBall.mpr (dist_eq_norm q y).le)
    have hbase : Tendsto (fun r : ℝ => r + ‖q - y‖) F (𝓝 ‖q - y‖) := by
      simpa only [zero_add] using h₀.add (tendsto_const_nhds (x := ‖q - y‖))
    refine le_of_tendsto_of_tendsto
      ((((htRay q hq).sub (htRay y hy)).sub tendsto_const_nhds).norm)
      ((tendsto_const_nhds.mul ((hpow _).tendsto.comp hbase)).mul tendsto_const_nhds)
      ?_
    filter_upwards [hI] with r hr
    have hsegment (w : Vec n) (hw : w ∈ S) :
        ‖T (g (r, w)) - L y‖ ≤ A * (r + ‖q - y‖) ^ (α : ℝ) := by
      have hd : ‖w - y‖ ≤ ‖q - y‖ := by
        simpa only [dist_eq_norm] using Metric.mem_closedBall.mp (hSD hw)
      exact (hMixed r hr w y (hSB hw) hy).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (add_nonneg hr.1.le (norm_nonneg _))
            (add_le_add le_rfl hd) hαr.le) hA)
    change ‖z (r, q) - z (r, y) - L y (q - y)‖ ≤
      A * (r + ‖q - y‖) ^ (α : ℝ) * ‖q - y‖
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := fun w : Vec n => z (r, w)) (f' := fun w : Vec n => T (g (r, w)))
      (φ := L y) (fun w hw => (hSlice r hr w (hSB hw)).hasFDerivWithinAt)
      hsegment hS hyS hqS

  have hDt (y : Vec n) (hy : y ∈ B) : HasFDerivAt t (L y) y := by
    refine hasFDerivAt_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr ?_)
    intro ε hε
    have hdist : Tendsto (fun q : Vec n => ‖q - y‖) (𝓝 y) (𝓝 0) := by
      have hnorm : ContinuousAt (fun q : Vec n => ‖q - y‖) y :=
        (continuous_id.continuousAt.sub continuous_const.continuousAt :
          ContinuousAt (fun q : Vec n => q - y) y).norm
      have hlim : Tendsto (fun q : Vec n => ‖q - y‖) (𝓝 y) (𝓝 ‖y - y‖) :=
        hnorm.tendsto
      rwa [sub_self, norm_zero] at hlim
    have hsmall : Tendsto (fun q : Vec n => A * ‖q - y‖ ^ (α : ℝ)) (𝓝 y) (𝓝 0) := by
      have hlim : Tendsto (fun q : Vec n => A * ‖q - y‖ ^ (α : ℝ)) (𝓝 y)
          (𝓝 (A * (0 : ℝ) ^ (α : ℝ))) :=
        (tendsto_const_nhds (x := A)).mul ((hpow 0).tendsto.comp hdist)
      rwa [Real.zero_rpow hαr.ne', mul_zero] at hlim
    have hεev : ∀ᶠ q in 𝓝 y, A * ‖q - y‖ ^ (α : ℝ) < ε :=
      hsmall.eventually (Iio_mem_nhds hε)
    filter_upwards [hB.mem_nhds hy, hεev] with q hq hqε
    exact (hRem y q hy hq).trans
      (mul_le_mul_of_nonneg_right hqε.le (norm_nonneg _))
  have hEq : Set.EqOn (fderiv ℝ t) L B := fun y hy => (hDt y hy).fderiv
  let K : ℝ≥0 := ⟨A, hA⟩
  have hHolder : HolderOnWith K α (fderiv ℝ t) B := by
    have hdist (y : Vec n) (hy : y ∈ B) (q : Vec n) (hq : q ∈ B) :
        dist (fderiv ℝ t y) (fderiv ℝ t q) ≤ (K : ℝ) * dist y q ^ (α : ℝ) := by
      change dist (fderiv ℝ t y) (fderiv ℝ t q) ≤ A * dist y q ^ (α : ℝ)
      rw [hEq hy, hEq hq, dist_eq_norm (L y) (L q), dist_eq_norm y q]
      exact hLbound y q hy hq
    first
    | exact holderOnWith_iff_dist.mpr hdist
    | intro y hy q hq
      have hh := ENNReal.ofReal_le_ofReal (hdist y hy q hq)
      simpa only [edist_dist, ENNReal.ofReal_mul K.coe_nonneg,
        ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hαr.le] using hh
  have hcont : ContinuousOn (fderiv ℝ t) B := by
    first
    | exact hHolder.continuousOn hα
    | exact hHolder.continuousOn hα.ne'
    | exact (hHolder.uniformContinuousOn hα).continuousOn
  refine ⟨t, ht, ?_, K, hHolder⟩
  change ContDiffOn ℝ (0 + 1) t B
  exact (contDiffOn_succ_iff_fderiv_of_isOpen hB).2
    ⟨fun y hy => (hDt y hy).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr hcont⟩

end Schauder
