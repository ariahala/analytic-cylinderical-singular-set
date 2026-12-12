import Schauder.Analyticity.ProjectedSystem.WeakSpineEquations.StationaryLowModeSpineBoundary
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationDiffQuot
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.ProdHalfSpace

/-!
# Green's identity above a positive radial face

A radial cutoff makes the Green current globally regular without changing
it on the integration region or on the lower face. The test's compact
support suppresses the upper and tangential boundary terms.
-/

namespace Schauder.Analyticity

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

noncomputable section

variable {n : ℕ}

/-- The scalar low-mode operator with divergence weight `r^m`. -/
def lowModeOp (m : ℕ) (u : Point n → ℝ) (p : Point n) : ℝ :=
  dirDeriv (radialDir n) (dirDeriv (radialDir n) u) p +
    ((m : ℝ) / p.1) * dirDeriv (radialDir n) u p +
    ∑ i : Fin n, dirDeriv (tangentDir i) (dirDeriv (tangentDir i) u) p

theorem translationOp_eq_lowModeOp {k : ℕ} (hk : 1 ≤ k) (u : Point n → ℝ) :
    translationOp k u = lowModeOp (k - 1) u := by
  funext p
  simp only [translationOp, lowModeOp, smul_eq_mul, Nat.cast_sub hk, Nat.cast_one]

theorem degreeOneOp_eq_lowModeOp (k : ℕ) (u : Point n → ℝ) :
    degreeOneOp k u = lowModeOp (k + 1) u := by
  funext p
  simp only [degreeOneOp, lowModeOp, smul_eq_mul, Nat.cast_add, Nat.cast_one]

private theorem isOpen_lowModeCylinder (n : ℕ) (R : ℝ) : IsOpen (cylinder n R) :=
  isOpen_Ioo.prod Metric.isOpen_ball

private theorem contDiffOn_lowModeDirDeriv {s : Set (Point n)} (hs : IsOpen s)
    {a b : ℕ∞ω} (hab : b + 1 ≤ a) {f : Point n → ℝ}
    (hf : ContDiffOn ℝ a f s) (v : Point n) :
    ContDiffOn ℝ b (dirDeriv v f) s := by
  intro p hp
  exact (((hf.contDiffAt (hs.mem_nhds hp)).fderiv_right hab).clm_apply
    contDiffAt_const).contDiffWithinAt

private theorem continuousOn_lowModeOp {R : ℝ} (m : ℕ) {u : Point n → ℝ}
    (hu : ContDiffOn ℝ 2 u (cylinder n R)) :
    ContinuousOn (lowModeOp m u) (cylinder n R) := by
  have hOpen := isOpen_lowModeCylinder n R
  have h₁ (v : Point n) : ContDiffOn ℝ 1 (dirDeriv v u) (cylinder n R) :=
    contDiffOn_lowModeDirDeriv hOpen (by norm_num) hu v
  have h₂ (v : Point n) : ContinuousOn (dirDeriv v (dirDeriv v u)) (cylinder n R) :=
    (contDiffOn_lowModeDirDeriv hOpen (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1) (h₁ v) v).continuousOn
  have hcoeff : ContinuousOn (fun p : Point n => (m : ℝ) / p.1) (cylinder n R) :=
    continuousOn_const.div continuous_fst.continuousOn (fun _ hp => hp.1.1.ne')
  exact ((h₂ _).add (hcoeff.mul (h₁ _).continuousOn)).add
    (continuousOn_finsetSum _ fun i _ => h₂ (tangentDir i))

private def greenCutoff (η : ℝ) (p : Point n) : ℝ :=
  Real.smoothTransition ((p.1 - η / 4) / (η / 4))

private theorem greenCutoff_eq_zero {η : ℝ} (hη : 0 < η) {p : Point n}
    (hp : p.1 ≤ η / 4) : greenCutoff η p = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) (by linarith))

private theorem greenCutoff_eq_one {η : ℝ} (hη : 0 < η) {p : Point n}
    (hp : η / 2 ≤ p.1) : greenCutoff η p = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith : 0 < η / 4)).mpr (by linarith))

private theorem contDiff_greenCutoff (η : ℝ) {a : ℕ∞} :
    ContDiff ℝ a (greenCutoff η : Point n → ℝ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_fst.sub contDiff_const).div_const _)

private theorem greenCutoff_contDiff_hasCompactSupport {R η : ℝ} (hη : 0 < η) {a : ℕ∞}
    (φ : TestFunction (doubledCylinder n R) ℝ ⊤) {f : Point n → ℝ}
    (hf : ContDiffOn ℝ a f (cylinder n R))
    (hz : ∀ p ∉ tsupport (fun q => φ q), f p = 0) :
    ContDiff ℝ a (fun p => greenCutoff η p * f p) ∧
      HasCompactSupport (fun p => greenCutoff η p * f p) := by
  let g (p : Point n) := greenCutoff η p * f p
  let K : Set (Point n) := tsupport (fun p => φ p) ∩ {p | η / 4 ≤ p.1}
  have hK : IsClosed K := (isClosed_tsupport _).inter (isClosed_le continuous_const continuous_fst)
  have hKC : K ⊆ cylinder n R := by
    intro p hp
    have hφ := φ.tsupport_subset hp.1
    exact ⟨⟨lt_of_lt_of_le (by linarith : 0 < η / 4) hp.2, hφ.1.2⟩, hφ.2⟩
  have hzero (p : Point n) (hp : p ∉ K) : g p = 0 := by
    by_cases h : p ∈ tsupport (fun q => φ q)
    · have hp' : ¬ η / 4 ≤ p.1 := fun hh => hp ⟨h, hh⟩
      simp only [g, greenCutoff_eq_zero hη (le_of_lt (lt_of_not_ge hp')), zero_mul]
    · simp only [g, hz p h, mul_zero]
  refine ⟨contDiff_iff_contDiffAt.mpr fun p => ?_, φ.hasCompactSupport.mono' ?_⟩
  · by_cases hp : p ∈ K
    · exact ((contDiff_greenCutoff η).contDiffAt.mul
        (hf.contDiffAt ((isOpen_lowModeCylinder n R).mem_nhds (hKC hp))))
    · have hC : ContDiffAt ℝ a (fun _ : Point n => (0 : ℝ)) p := contDiffAt_const
      refine hC.congr_of_eventuallyEq ?_
      filter_upwards [hK.isOpen_compl.mem_nhds hp] with q hq using hzero q hq
  · intro p hp
    by_contra hp'
    exact hp (by simp only [hz p hp', mul_zero])

private def greenHalfspace (n : ℕ) (η : ℝ) : Set (Point n) := {p | η < p.1}

private theorem measurableSet_greenHalfspace (n : ℕ) (η : ℝ) :
    MeasurableSet (greenHalfspace n η) := measurableSet_lt measurable_const measurable_fst

private theorem volume_restrict_greenHalfspace (n : ℕ) (η : ℝ) :
    (volume : Measure (Point n)).restrict (greenHalfspace n η) =
      ((volume : Measure ℝ).restrict (Ioi η)).prod (volume : Measure (Vec n)) := by
  have h : greenHalfspace n η = Ioi η ×ˢ (univ : Set (Vec n)) := by
    ext p
    simp [greenHalfspace]
  rw [h, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

private theorem greenHalfspace_directionalIntegrals {J : Point n → ℝ}
    (hJ : ContDiff ℝ 1 J) (hJc : HasCompactSupport J) (η : ℝ) :
    ((∫ p in greenHalfspace n η, dirDeriv (radialDir n) J p) =
        -(∫ y : Vec n, J (η, y))) ∧
      ∀ i : Fin n, (∫ p in greenHalfspace n η, dirDeriv (tangentDir i) J p) = 0 := by
  let L : WithLp 2 (Point n) ≃L[ℝ] Point n := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Vec n)
  have hC : ContDiff ℝ 1 (J ∘ L) := hJ.comp L.contDiff
  have hc : HasCompactSupport (J ∘ L) := hJc.comp_isClosedEmbedding L.toHomeomorph.isClosedEmbedding
  have hL (p : Point n) : L (WithLp.toLp 2 p) = p := rfl
  have hd (p v : Point n) :
      fderiv ℝ (J ∘ L) (WithLp.toLp 2 p) (WithLp.toLp 2 v) = dirDeriv v J p := by
    have h := ((hJ.differentiable (by norm_num) (L (WithLp.toLp 2 p))).hasFDerivAt.comp
      (WithLp.toLp 2 p) L.hasFDerivAt).fderiv
    exact congrArg (fun D : WithLp 2 (Point n) →L[ℝ] ℝ => D (WithLp.toLp 2 v)) h
  constructor
  · rw [volume_restrict_greenHalfspace]
    simpa only [hd, radialDir, Function.comp_apply, hL] using
      (TauCeti.integral_prod_fderiv_normal hC hc η)
  · intro i
    rw [volume_restrict_greenHalfspace]
    simpa only [hd, tangentDir] using
      (TauCeti.integral_prod_fderiv_tangent hC hc η (EuclideanSpace.single i 1))

private theorem lowModeDirDeriv_eq_zero_off_support (v : Point n) {f : Point n → ℝ}
    {p : Point n} (hp : p ∉ tsupport f) : dirDeriv v f p = 0 := by
  simp only [dirDeriv, fderiv_of_notMem_tsupport ℝ hp, zero_apply]

private theorem lowModeOp_eq_zero_off_support (m : ℕ) {f : Point n → ℝ}
    {p : Point n} (hp : p ∉ tsupport f) : lowModeOp m f p = 0 := by
  have h₂ (v : Point n) : dirDeriv v (dirDeriv v f) p = 0 :=
    lowModeDirDeriv_eq_zero_off_support v
      (fun hv => hp (tsupport_fderiv_apply_subset ℝ v (f := f) hv))
  simp only [lowModeOp, h₂, lowModeDirDeriv_eq_zero_off_support _ hp, mul_zero, add_zero,
    Finset.sum_const_zero]

private def greenCurrent (m : ℕ) (u φ : Point n → ℝ) (v p : Point n) : ℝ :=
  p.1 ^ m * (φ p * dirDeriv v u p - dirDeriv v φ p * u p)

private theorem contDiffOn_greenCurrent {s : Set (Point n)} (hs : IsOpen s) (m : ℕ)
    {u φ : Point n → ℝ} (hu : ContDiffOn ℝ 2 u s) (hφ : ContDiffOn ℝ 2 φ s) (v : Point n) :
    ContDiffOn ℝ 1 (greenCurrent m u φ v) s := by
  have hU := contDiffOn_lowModeDirDeriv hs (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2) hu v
  have hΦ := contDiffOn_lowModeDirDeriv hs (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2) hφ v
  exact (contDiff_fst.pow m).contDiffOn.mul
    (((hφ.of_le (by norm_num)).mul hU).sub (hΦ.mul (hu.of_le (by norm_num))))

private theorem greenCurrent_dirDeriv (m : ℕ) {u φ : Point n → ℝ} {p : Point n}
    (hp : p.1 ≠ 0) (hu : ContDiffAt ℝ 2 u p) (hφ : ContDiffAt ℝ 2 φ p) (v : Point n) :
    dirDeriv v (greenCurrent m u φ v) p =
      p.1 ^ m * (φ p * dirDeriv v (dirDeriv v u) p - dirDeriv v (dirDeriv v φ) p * u p) +
      ((m : ℝ) / p.1) * v.1 * greenCurrent m u φ v p := by
  have hu₁ := ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const :
    ContDiffAt ℝ 1 (dirDeriv v u) p).differentiableAt (by norm_num)
  have hφ₁ := ((hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const :
    ContDiffAt ℝ 1 (dirDeriv v φ) p).differentiableAt (by norm_num)
  have hW := ((ContinuousLinearMap.fst ℝ ℝ (Vec n)).hasFDerivAt (x := p)).pow m
  have hbr := ((hφ.differentiableAt (by norm_num)).hasFDerivAt.mul hu₁.hasFDerivAt).sub
    (hφ₁.hasFDerivAt.mul (hu.differentiableAt (by norm_num)).hasFDerivAt)
  have hPow : (m : ℝ) * p.1 ^ (m - 1) = ((m : ℝ) / p.1) * p.1 ^ m := by
    cases m with
    | zero => simp
    | succ m =>
      rw [Nat.succ_sub_one, pow_succ]
      field_simp [hp]
  unfold greenCurrent dirDeriv
  have hder := (hW.mul hbr).fderiv
  change fderiv ℝ (fun q : Point n =>
    q.1 ^ m * (φ q * fderiv ℝ u q v - fderiv ℝ φ q v * u q)) p = _ at hder
  rw [hder]
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
    Pi.mul_apply, Pi.sub_apply, smul_eq_mul, nsmul_eq_mul, hPow]
  ring

private theorem greenHalfspace_test_notMem_support {R η : ℝ} (hη : 0 < η)
    (φ : TestFunction (doubledCylinder n R) ℝ ⊤) {p : Point n}
    (hp : p ∈ greenHalfspace n η) (hOut : p ∉ cylinder n R) :
    p ∉ tsupport (fun q => φ q) := by
  intro h
  have hD := φ.tsupport_subset h
  exact hOut ⟨⟨hη.trans hp, hD.1.2⟩, hD.2⟩

set_option maxHeartbeats 600000 in
/-- The weighted Green identity on the truncated positive cylinder. The
lower face is the only boundary contribution and has the sign used in
`lowMode_weakIntegral_eq_of_truncatedGreen`. -/
theorem lowMode_integral_eq_add_spineBoundary {R η : ℝ} (hη : 0 < η) (m : ℕ)
    {u : Point n → ℝ} (hu : ContDiffOn ℝ 2 u (cylinder n R))
    (φ : TestFunction (doubledCylinder n R) ℝ ⊤) :
    (∫ p in cylinder n R ∩ {p : Point n | η < p.1}, p.1 ^ m * (lowModeOp m (fun q => φ q) p * u p)) =
      (∫ p in cylinder n R ∩ {p : Point n | η < p.1}, p.1 ^ m * (φ p * lowModeOp m u p)) +
        lowModeSpineBoundary m R u (fun q => φ q) η := by
  let f : Point n → ℝ := fun p => φ p
  let H := greenHalfspace n η
  let T := cylinder n R ∩ H
  let w (p : Point n) : ℝ := p.1 ^ m
  let χ : Point n → ℝ := greenCutoff η
  let A (p : Point n) := w p * (lowModeOp m f p * u p)
  let B (p : Point n) := w p * (f p * lowModeOp m u p)
  let J (v p : Point n) := χ p * greenCurrent m u f v p
  have hH : MeasurableSet H := measurableSet_greenHalfspace n η
  have hOpen := isOpen_lowModeCylinder n R
  have hf : ContDiff ℝ 2 f := φ.contDiff.of_le (by simp)
  have hχ (p : Point n) (hp : p ∈ H) : χ p = 1 :=
    greenCutoff_eq_one hη (by have : η < p.1 := hp; linarith)
  have hA₀ (p : Point n) (hp : p ∉ tsupport f) : A p = 0 := by
    simp only [A, lowModeOp_eq_zero_off_support m hp, zero_mul, mul_zero]
  have hB₀ (p : Point n) (hp : p ∉ tsupport f) : B p = 0 := by
    simp only [B, image_eq_zero_of_notMem_tsupport hp, zero_mul, mul_zero]
  have hJ₀ (v p : Point n) (hp : p ∉ tsupport f) : greenCurrent m u f v p = 0 := by
    simp only [greenCurrent, image_eq_zero_of_notMem_tsupport hp,
      lowModeDirDeriv_eq_zero_off_support v hp, zero_mul, sub_self, mul_zero]
  have hw : Continuous w := continuous_fst.pow m
  have hA := greenCutoff_contDiff_hasCompactSupport (a := 0) hη φ
    (contDiffOn_zero.mpr (hw.continuousOn.mul
      ((continuousOn_lowModeOp m hf.contDiffOn).mul hu.continuousOn))) hA₀
  have hB := greenCutoff_contDiff_hasCompactSupport (a := 0) hη φ
    (contDiffOn_zero.mpr (hw.continuousOn.mul
      (hf.continuous.continuousOn.mul (continuousOn_lowModeOp m hu)))) hB₀
  have hJ (v : Point n) : ContDiff ℝ 1 (J v) ∧ HasCompactSupport (J v) :=
    greenCutoff_contDiff_hasCompactSupport (a := 1) hη φ
      (contDiffOn_greenCurrent hOpen m hu hf.contDiffOn v) (hJ₀ v)
  have hAi : IntegrableOn (fun p => χ p * A p) H :=
    (hA.1.continuous.integrable_of_hasCompactSupport hA.2).integrableOn
  have hBi : IntegrableOn (fun p => χ p * B p) H :=
    (hB.1.continuous.integrable_of_hasCompactSupport hB.2).integrableOn
  have hJi (v : Point n) : IntegrableOn (dirDeriv v (J v)) H := by
    have hcont : Continuous (dirDeriv v (J v)) :=
      (((hJ v).1.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous
    exact (hcont.integrable_of_hasCompactSupport ((hJ v).2.fderiv_apply ℝ v)).integrableOn
  have hNormal :
      (∫ p in H, dirDeriv (radialDir n) (J (radialDir n)) p) =
        -(lowModeSpineBoundary m R u f η) := by
    have hSlice (y : Vec n) :
        J (radialDir n) (η, y) = greenCurrent m u f (radialDir n) (η, y) := by
      simp only [J, χ, greenCutoff_eq_one hη (by linarith : η / 2 ≤ ((η, y) : Point n).1), one_mul]
    have hFace : (∫ y : Vec n, J (radialDir n) (η, y)) = lowModeSpineBoundary m R u f η := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball (0 : Vec n) R)
        (f := fun y => J (radialDir n) (η, y)) (fun y hy => by
          rw [hSlice, hJ₀ _ _]
          exact fun hs => hy (φ.tsupport_subset hs).2)]
      apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
      intro y _
      simp only [hSlice, greenCurrent, smul_eq_mul]
    rw [(greenHalfspace_directionalIntegrals (hJ _).1 (hJ _).2 η).1, hFace]
  have hTangent (i : Fin n) : (∫ p in H, dirDeriv (tangentDir i) (J (tangentDir i)) p) = 0 :=
    (greenHalfspace_directionalIntegrals (hJ _).1 (hJ _).2 η).2 i
  let divJ (p : Point n) := dirDeriv (radialDir n) (J (radialDir n)) p +
    ∑ i : Fin n, dirDeriv (tangentDir i) (J (tangentDir i)) p
  have hSumI : IntegrableOn (fun p => ∑ i : Fin n, dirDeriv (tangentDir i) (J (tangentDir i)) p) H :=
    integrable_finsetSum _ (fun i _ => hJi (tangentDir i))
  have hDiv : (∫ p in H, divJ p) = -(lowModeSpineBoundary m R u f η) := by
    change (∫ p in H, dirDeriv (radialDir n) (J (radialDir n)) p +
      ∑ i : Fin n, dirDeriv (tangentDir i) (J (tangentDir i)) p) = _
    rw [integral_add (hJi (radialDir n)) hSumI,
      integral_finsetSum _ (fun i _ => hJi (tangentDir i)), hNormal]
    simp only [hTangent, Finset.sum_const_zero, add_zero]
  have hD (p : Point n) (hp : p ∈ H) : divJ p = χ p * B p - χ p * A p := by
    by_cases hpc : p ∈ cylinder n R
    · have hJ' (v : Point n) : dirDeriv v (J v) p = dirDeriv v (greenCurrent m u f v) p := by
        have he : J v =ᶠ[𝓝 p] greenCurrent m u f v := by
          filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with q hq
          simp only [J, hχ q hq, one_mul]
        simp only [dirDeriv, he.fderiv_eq]
      have hDx (v : Point n) := greenCurrent_dirDeriv m hpc.1.1.ne'
        (hu.contDiffAt (hOpen.mem_nhds hpc)) hf.contDiffAt v
      have hrad : (radialDir n).1 = 1 := rfl
      have htan (i : Fin n) : (tangentDir i).1 = 0 := rfl
      let du (i : Fin n) := dirDeriv (tangentDir i) (dirDeriv (tangentDir i) u) p
      let dφ (i : Fin n) := dirDeriv (tangentDir i) (dirDeriv (tangentDir i) f) p
      have hTy (i : Fin n) :
          dirDeriv (tangentDir i) (J (tangentDir i)) p =
            p.1 ^ m * (f p * du i - dφ i * u p) := by
        rw [hJ', hDx, htan, mul_zero, zero_mul, add_zero]
      have hAx : (∑ i : Fin n, dirDeriv (tangentDir i) (J (tangentDir i)) p) =
          p.1 ^ m * (f p * ∑ i, du i) - p.1 ^ m * ((∑ i, dφ i) * u p) := by
        simp only [hTy, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      dsimp only [divJ]
      rw [hAx]
      simp only [hχ p hp, one_mul, hJ', hDx, hrad,
        greenCurrent, A, B, lowModeOp, w, mul_one, du, dφ]
      ring
    · have hs := greenHalfspace_test_notMem_support hη φ hp hpc
      have hDzero (v : Point n) : dirDeriv v (J v) p = 0 := by
        have he : J v =ᶠ[𝓝 p] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hs] with q hq
          simp only [J, hJ₀ v q hq, mul_zero]
        simp only [dirDeriv, he.fderiv_eq, fderiv_const_apply, zero_apply]
      simp only [divJ, hDzero, Finset.sum_const_zero, add_zero, hA₀ p hs, hB₀ p hs, mul_zero, sub_self]
  have hDiff : (∫ p in H, divJ p) =
      (∫ p in H, χ p * B p) - ∫ p in H, χ p * A p := by
    rw [← integral_sub hBi hAi]
    exact setIntegral_congr_fun hH hD
  have hReduce (g : Point n → ℝ) (hg : ∀ p ∉ tsupport f, g p = 0) :
      (∫ p in H, χ p * g p) = ∫ p in T, g p := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hH (inter_subset_right (s := cylinder n R))
      (fun p hp => by
        have hOut : p ∉ cylinder n R := fun hc => hp.2 ⟨hc, hp.1⟩
        simp only [hg p (greenHalfspace_test_notMem_support hη φ hp.1 hOut), mul_zero])]
    apply setIntegral_congr_fun (hOpen.measurableSet.inter hH)
    intro p hp
    simp only [hχ p hp.2, one_mul]
  rw [hReduce A hA₀, hReduce B hB₀] at hDiff
  change (∫ p in T, A p) = (∫ p in T, B p) + lowModeSpineBoundary m R u f η
  linarith only [hDiv, hDiff]

set_option maxHeartbeats 600000 in
/-- A classical scalar low-mode equation with bounded mode, weighted
radial derivative and source gives the weak identity up to the spine.
Here `a` is the radial pole order of the source. -/
theorem lowMode_weakIntegral_of_classical {m a b : ℕ} (hbm : b < m) (ham : a ≤ m)
    {R : ℝ} (hR : 0 < R) {u Q : Point n → ℝ} (hu : ContDiffOn ℝ 2 u (cylinder n R))
    {U D C : ℝ} (hU : ∀ p ∈ cylinder n R, ‖u p‖ ≤ U)
    (hD : ∀ p ∈ cylinder n R, p.1 ^ b * ‖dirDeriv (radialDir n) u p‖ ≤ D)
    (hQ : ∀ p ∈ cylinder n R, ‖Q p‖ ≤ C)
    (hEq : ∀ p ∈ cylinder n R, lowModeOp m u p = (p.1 ^ a)⁻¹ * Q p)
    (φ : TestFunction (doubledCylinder n R) ℝ ⊤) :
    (∫ p in cylinder n R, p.1 ^ m * (lowModeOp m (fun q => φ q) p * u p)) =
      ∫ p in cylinder n R, p.1 ^ (m - a) * (φ p * Q p) := by
  let f : Point n → ℝ := fun p => φ p
  let A (p : Point n) := p.1 ^ m * (lowModeOp m f p * u p)
  let B (p : Point n) := p.1 ^ m * (f p * lowModeOp m u p)
  let S (p : Point n) := p.1 ^ (m - a) * (f p * Q p)
  have hCyl := (isOpen_lowModeCylinder n R).measurableSet
  have hφ : ContDiff ℝ 2 f := φ.contDiff.of_le (by simp)
  have hm : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
  have hAi : IntegrableOn A (cylinder n R) := by
    have h := integrableOn_weightedModelTest (m - 1) (m : ℝ) hu.continuousOn hU hφ
    simp only [hm] at h
    change IntegrableOn (fun p => u p * lowModeOp m f p * p.1 ^ m) (cylinder n R) at h
    have hAg : EqOn A (fun p => u p * lowModeOp m f p * p.1 ^ m) (cylinder n R) :=
      fun p _ => by dsimp only [A]; ring
    exact (integrableOn_congr_fun hAg hCyl).mpr h
  have hQeq (p : Point n) (hp : p ∈ cylinder n R) :
      p.1 ^ a * lowModeOp m u p = Q p := by
    rw [hEq p hp, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp.1.1.ne'), one_mul]
  have hQc : ContinuousOn Q (cylinder n R) :=
    ((continuous_fst.pow a).continuousOn.mul (continuousOn_lowModeOp m hu)).congr
      (fun p hp => (hQeq p hp).symm)
  have hS : IntegrableOn S (cylinder n R) := by
    have h := integrableOn_mul_of_cylinder_bound hQc hQ (hφ.continuous.mul (continuous_fst.pow (m - a)))
    have hSq : EqOn S (fun p => Q p * (f p * p.1 ^ (m - a))) (cylinder n R) :=
      fun p _ => by dsimp only [S]; ring
    exact (integrableOn_congr_fun hSq hCyl).mpr h
  have hBS : EqOn B S (cylinder n R) := by
    intro p hp
    calc
      B p = p.1 ^ (m - a) * (f p * (p.1 ^ a * lowModeOp m u p)) := by
        unfold B
        rw [show p.1 ^ m = p.1 ^ (m - a) * p.1 ^ a by rw [← pow_add, Nat.sub_add_cancel ham]]
        ring
      _ = S p := by rw [hQeq p hp]
  have hBi : IntegrableOn B (cylinder n R) := (integrableOn_congr_fun hBS hCyl).mpr hS
  have hW := lowMode_weakIntegral_eq_of_truncatedGreen hbm hR u φ hU hD A B hAi hBi
    (fun η hη => lowMode_integral_eq_add_spineBoundary hη.1 m hu φ)
  exact hW.trans (setIntegral_congr_fun hCyl hBS)

end

end Schauder.Analyticity
