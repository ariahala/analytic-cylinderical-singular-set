import Schauder.Estimates.DegreeOne.Height.DegreeOneHeightWeakAll
import Schauder.PDE.Interior.Poisson.InteriorWeakPoissonSchauder
import Schauder.PDE.Interior.Poisson.WeakPoissonRepresentativeRestriction
import Schauder.PDE.Radial.Coordinates.FlatRadialForcingHolder
import Schauder.PDE.Radial.Lifting.FlatRadialSourceIntegrability
import Schauder.PDE.Interior.Poisson.WeakPoissonCoordinateSmul
import Schauder.Analysis.Calculus.CoordinateProductHessian

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology

private theorem integrableOn_degree_one_height_source {k n d : ℕ} (hk : 1 ≤ k)
    {α K : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1) (i : Fin k)
    (f : Point n → Vec d) (hf : ContinuousOn f (cylinder n 1))
    (hdecay : ∀ p ∈ cylinder n 1, ‖f p‖ ≤ (K : ℝ) * p.1 ^ (α : ℝ)) :
    let L : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
    IntegrableOn (fun x : Vec (k + n) =>
      ((L x).1 i / ‖(L x).1‖ ^ 2) • f (‖(L x).1‖, (L x).2))
      (Metric.ball 0 1) := by
  intro L
  let D : Set (Vec k × Vec n) := Metric.ball 0 1 ×ˢ Metric.ball 0 1
  let U : Set (Vec k × Vec n) := D \ {p | p.1 = 0}
  let T (p : Vec k × Vec n) : Point n := (‖p.1‖, p.2)
  let a (p : Vec k × Vec n) : ℝ := p.1 i / ‖p.1‖
  let G₀ (p : Vec k × Vec n) : Vec d := a p • f (T p)
  let G := U.indicator G₀
  have hUopen : IsOpen U := (Metric.isOpen_ball.prod Metric.isOpen_ball).sdiff
    (isClosed_eq continuous_fst continuous_const)
  have hTmem : MapsTo T U (cylinder n 1) := by
    intro p hp
    exact ⟨⟨norm_pos_iff.mpr hp.2, by simpa only [Metric.mem_ball, dist_zero_right] using hp.1.1⟩,
      hp.1.2⟩
  have ha : ContinuousOn a U :=
    ((EuclideanSpace.proj i).continuous.comp continuous_fst).continuousOn.div
      continuous_fst.norm.continuousOn (fun p hp => (norm_pos_iff.mpr hp.2).ne')
  have hGcont : ContinuousOn G₀ U := ha.smul
    (hf.comp (continuous_fst.norm.prodMk continuous_snd).continuousOn hTmem)
  have hGmeas : AEStronglyMeasurable G (volume.restrict D) :=
    ((aestronglyMeasurable_indicator_iff hUopen.measurableSet).2
      (hGcont.aestronglyMeasurable hUopen.measurableSet)).mono_ac
        Measure.restrict_le_self.absolutelyContinuous
  have hGdecay (p : Vec k × Vec n) (hp : p ∈ D) (hp₀ : p.1 ≠ 0) :
      ‖G p‖ ≤ (K : ℝ) * ‖p.1‖ ^ (α : ℝ) := by
    have ha₁ : |a p| ≤ 1 := by
      rw [show a p = p.1 i / ‖p.1‖ from rfl, abs_div, abs_of_nonneg (norm_nonneg p.1)]
      exact (div_le_one (norm_pos_iff.mpr hp₀)).2 (PiLp.norm_apply_le p.1 i)
    rw [show G p = G₀ p from indicator_of_mem (show p ∈ U from ⟨hp, hp₀⟩) G₀,
      show G₀ p = a p • f (T p) from rfl, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha₁).trans (hdecay _ (hTmem ⟨hp, hp₀⟩))
  have h := integrableOn_flatRadialLift_div_radius k n d hk α hα hα₁ K G hGmeas hGdecay
  refine h.congr ?_
  have hB : MeasurableSet (Metric.ball (0 : Vec (k + n)) 1) := Metric.isOpen_ball.measurableSet
  filter_upwards [ae_restrict_mem hB] with x hx
  change ‖(L x).1‖⁻¹ • G (L x) =
    ((L x).1 i / ‖(L x).1‖ ^ 2) • f (T (L x))
  by_cases hx₀ : (L x).1 = 0
  · simp [hx₀]
  · have hxU : L x ∈ U := ⟨mapsTo_finAddEquivProd_ball k n 1 hx, hx₀⟩
    rw [show G (L x) = G₀ (L x) from indicator_of_mem hxU G₀]
    change ‖(L x).1‖⁻¹ • (((L x).1 i / ‖(L x).1‖) • f (T (L x))) =
      ((L x).1 i / ‖(L x).1‖ ^ 2) • f (T (L x))
    rw [smul_smul]
    congr 1
    simp only [div_eq_mul_inv, pow_two]
    ring

private theorem integral_smul_test_finsetSum {N d : ℕ} {ι : Type*} [Fintype ι]
    {U : Set (Vec N)} {c : Vec N → ℝ} (hc : Continuous c) (hcc : HasCompactSupport c)
    (hcU : tsupport c ⊆ U) {v : ι → Vec N → Vec d}
    (hv : ∀ i, LocallyIntegrableOn (v i) U volume) :
    (∫ x in U, c x • ∑ i, v i x) = ∑ i, ∫ x in U, c x • v i x := by
  classical
  have hi (i : ι) : IntegrableOn (fun x => c x • v i x) U := by
    have h := ((hv i).integrableOn_compact_subset hcU hcc).continuousOn_smul hc.continuousOn hcc
    have hs := tsupport_smul_subset_left c (v i)
    exact ((integrableOn_iff_integrable_of_support_subset
      ((subset_tsupport (fun x => c x • v i x)).trans hs)).mp h).integrableOn
  simp_rw [Finset.smul_sum]
  exact integral_finsetSum Finset.univ (fun i _ => hi i)

/-- The degree-one quadratic product satisfies the interior Hölder Hessian
estimate after summing the coordinate product equations. -/
theorem exists_degree_one_quadratic_interior_estimate
    (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (α : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ (d : ℕ) (M A K : ℝ≥0) (z f : Point n → Vec d),
    ContDiffOn ℝ 2 z (cylinder n 1) → cylSup 1 z < ⊤ →
    (∀ p ∈ cylinder n 1, ‖p.1 • z p‖ ≤ (M : ℝ)) →
    cylHolder α 1 f ≤ (K : ℝ≥0∞) →
    (∀ p ∈ cylinder n 1, ‖f p‖ ≤ (K : ℝ) * p.1 ^ (α : ℝ)) →
    (∀ p ∈ cylinder n 1, degreeOneOp k z p = (p.1 ^ 2)⁻¹ • f p) →
    degree_one_weak k z f →
    let L : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
    let O : Set (Vec (k + n)) := Metric.ball 0 (3 / 4)
    let O' : Set (Vec (k + n)) := Metric.ball 0 (23 / 32)
    let W (i : Fin k) (x : Vec (k + n)) := (L x).1 i • z (‖(L x).1‖, (L x).2)
    let Q (x : Vec (k + n)) := ∑ i : Fin k, x (Fin.castAdd n i) • W i x
    (∀ i : Fin k, ContDiffOn ℝ 1 (W i) O ∧ (∀ x ∈ O, ‖W i x‖ ≤ (M : ℝ)) ∧
      (∀ x ∈ O, ‖fderiv ℝ (W i) x‖ ≤ (A : ℝ)) ∧
      HolderOnWith A α (fderiv ℝ (W i)) O) →
    ContDiffOn ℝ 2 Q O' ∧
      (∀ x ∈ O', ‖fderiv ℝ (fderiv ℝ Q) x‖ ≤ ((C * (M + A + K) : ℝ≥0) : ℝ)) ∧
      HolderOnWith (C * (M + A + K)) α (fderiv ℝ (fderiv ℝ Q)) O' ∧
      (∀ x, Q x = ‖(L x).1‖ ^ 2 • z (‖(L x).1‖, (L x).2)) := by
  obtain ⟨C, hC⟩ := interior_poisson_schauder_of_c1_ball_three_quarters (k + n) α hα hα₁
  refine ⟨C * (3 + 5 * (k : ℝ≥0)), ?_⟩
  intro d M A K z f hz hzSup hzM hf hdec hEq hw L O O' W Q hW
  let B : Set (Vec (k + n)) := Metric.ball 0 1
  let j (i : Fin k) : Fin (k + n) := Fin.castAdd n i
  let e := EuclideanSpace.basisFun (Fin (k + n)) ℝ
  let r (x : Vec (k + n)) := ‖(L x).1‖
  let Y (x : Vec (k + n)) : Point n := (r x, (L x).2)
  let G (x : Vec (k + n)) := if (L x).1 = 0 then 0 else f (Y x)
  let F (i : Fin k) (x : Vec (k + n)) := ((L x).1 i / r x ^ 2) • f (Y x)
  let D (i : Fin k) (x : Vec (k + n)) := fderiv ℝ (W i) x (e (j i))
  let P (i : Fin k) (x : Vec (k + n)) := x (j i) • W i x
  let S (i : Fin k) (x : Vec (k + n)) := x (j i) • F i x + (2 : ℝ) • D i x
  let H (x : Vec (k + n)) := G x + (2 : ℝ) • (∑ i, D i x)
  let b : ℝ≥0 := k
  have hOB : O ⊆ B := Metric.ball_subset_ball (by norm_num)
  have hfFin := hf.trans_lt (show (K : ℝ≥0∞) < ⊤ by simp)
  have hF (i : Fin k) : LocallyIntegrableOn (F i) O volume :=
    ((integrableOn_degree_one_height_source hk hα hα₁ i f
      (uniformContinuousOn_of_cylHolder hα hfFin).continuousOn hdec).mono_set hOB).locallyIntegrableOn
  have hP (i : Fin k) : ContDiffOn ℝ 1 (P i) O :=
    (EuclideanSpace.proj (j i)).contDiff.contDiffOn.smul (hW i).1
  have hS (i : Fin k) : LocallyIntegrableOn (S i) O volume :=
    weakPoisson_coordinate_smul_source_locallyIntegrableOn (j i)
      Metric.isOpen_ball (hW i).1 (hF i)
  have hGsum (x : Vec (k + n)) : (∑ i, x (j i) • F i x) = G x := by
    by_cases hx : (L x).1 = 0
    · simp [F, G, r, hx]
    · have hr : r x ^ 2 ≠ 0 := pow_ne_zero _ (norm_pos_iff.mpr hx).ne'
      have hc (i : Fin k) : x (j i) = (L x).1 i := rfl
      simp only [F, G, ite_eq_right hx, hc, smul_smul, ← mul_div_assoc, ← pow_two,
        ← Finset.sum_smul, ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq]
      change (r x ^ 2 / r x ^ 2) • f (Y x) = _
      rw [div_self hr, one_smul]
  have hHS (x : Vec (k + n)) : (∑ i, S i x) = H x := by
    simp only [S, H, Finset.sum_add_distrib, ← Finset.smul_sum, hGsum]
  have hQeq (x : Vec (k + n)) : Q x = r x ^ 2 • z (Y x) := by
    have hc (i : Fin k) : x (j i) = (L x).1 i := rfl
    change (∑ i, x (j i) • ((L x).1 i • z (Y x))) = _
    simp only [hc, smul_smul, ← Finset.sum_smul, ← pow_two,
      ← EuclideanSpace.real_norm_sq_eq, r]
  have hQ : ContDiffOn ℝ 1 Q O := by
    exact ContDiffOn.sum (fun i _ => hP i)
  have hQD (x : Vec (k + n)) (hx : x ∈ O) :
      ‖fderiv ℝ Q x‖ ≤ ((b * (M + A) : ℝ≥0) : ℝ) := by
    have hPi (i : Fin k) : DifferentiableAt ℝ (P i) x :=
      ((hP i).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by decide)
    change ‖fderiv ℝ (fun x => ∑ i, P i x) x‖ ≤ _
    rw [fderiv_fun_sum (fun i _ => hPi i)]
    calc
      _ ≤ ∑ i, ‖fderiv ℝ (P i) x‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin k, ((M : ℝ) + (A : ℝ)) := Finset.sum_le_sum fun i _ =>
        norm_fderiv_coordinate_smul_le_of_mem_ball_three_quarters (j i) hx
          (((hW i).1.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by decide))
          ((hW i).2.1 x hx) ((hW i).2.2.1 x hx)
      _ = _ := by simp [b, nsmul_eq_mul, mul_add]
  have hDS (i : Fin k) (x : Vec (k + n)) (hx : x ∈ O) : ‖D i x‖ ≤ (A : ℝ) := by
    have h := (fderiv ℝ (W i) x).le_opNorm (e (j i))
    simpa only [D, e, OrthonormalBasis.norm_eq_one, mul_one] using h.trans
      (mul_le_mul_of_nonneg_right ((hW i).2.2.1 x hx) (norm_nonneg _))
  have hDHolder (i : Fin k) : HolderOnWith A α (D i) O := by
    let E := ContinuousLinearMap.apply ℝ (Vec d) (e (j i))
    have hE : LipschitzWith 1 E := by
      refine LipschitzWith.of_dist_le_mul fun P Q => ?_
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
      simpa only [E, ContinuousLinearMap.apply_apply, e, OrthonormalBasis.norm_eq_one, mul_one]
        using (P - Q).le_opNorm (e (j i))
    have h := hE.holderWith.comp_holderOnWith (hW i).2.2.2
    simp only [NNReal.coe_one, NNReal.rpow_one, one_mul] at h
    change HolderOnWith A α (D i) O at h
    exact h
  obtain ⟨hGHolder, hGsize⟩ := holderOnWith_flatRadialForcing (k := k) hα hα₁ f hf hdec
  have hHM (x : Vec (k + n)) (hx : x ∈ O) :
      ‖H x‖ ≤ ((K + 2 * b * A : ℝ≥0) : ℝ) := by
    have hxB : ‖x‖ < 1 := by
      simpa only [dist_zero_right] using Metric.mem_ball.mp (hOB hx)
    have hr : r x ≤ 1 := (finAddEquivProd_norm_le k n x).1.trans hxB.le
    have hGx := (hGsize x (hOB hx)).trans
      (mul_le_of_le_one_right K.coe_nonneg (Real.rpow_le_one (norm_nonneg _) hr α.coe_nonneg))
    have hDx : ‖∑ i, D i x‖ ≤ (b : ℝ) * (A : ℝ) := by
      calc
        _ ≤ ∑ i, ‖D i x‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin k, (A : ℝ) := Finset.sum_le_sum (fun i _ => hDS i x hx)
        _ = _ := by simp [b, nsmul_eq_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    simpa only [mul_assoc] using add_le_add hGx (mul_le_mul_of_nonneg_left hDx (by norm_num : (0 : ℝ) ≤ 2))
  have hHH : HolderOnWith (2 * K + 2 * b * A) α H O := by
    intro x hx y hy
    have hGxy := hGHolder.dist_le (hOB hx) (hOB hy)
    have hDxy : ‖(∑ i, D i x) - (∑ i, D i y)‖ ≤
        (b : ℝ) * ((A : ℝ) * dist x y ^ (α : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ i, ‖D i x - D i y‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin k, (A : ℝ) * dist x y ^ (α : ℝ) :=
          Finset.sum_le_sum (fun i _ => by simpa only [dist_eq_norm] using (hDHolder i).dist_le hx hy)
        _ = _ := by simp [b, nsmul_eq_mul]
    have hxy : dist (H x) (H y) ≤ ((2 * K + 2 * b * A : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
      rw [dist_eq_norm] at hGxy ⊢
      have hsplit : H x - H y = (G x - G y) + (2 : ℝ) • ((∑ i, D i x) - (∑ i, D i y)) := by
        simp only [H, smul_sub]
        abel
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast
      calc
        _ ≤ ((2 * K : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) +
            2 * ((b : ℝ) * ((A : ℝ) * dist x y ^ (α : ℝ))) :=
          add_le_add hGxy (mul_le_mul_of_nonneg_left hDxy (by norm_num))
        _ = _ := by simp only [NNReal.coe_mul, NNReal.coe_ofNat]; ring
    have hh := ENNReal.ofReal_le_ofReal hxy
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg] at hh
    simpa only [edist_dist] using hh
  have hweak (φ : Vec (k + n) → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hφc : HasCompactSupport φ) (hφO : tsupport φ ⊆ O) :
      (∫ x in O, (∑ a, fderiv ℝ (fun z => fderiv ℝ φ z (e a)) x (e a)) • Q x) =
        ∫ x in O, φ x • H x := by
    let lap (x : Vec (k + n)) := ∑ a, fderiv ℝ (fderiv ℝ φ) x (e a) (e a)
    have hLap (x : Vec (k + n)) (a : Fin (k + n)) :
        fderiv ℝ (fun z => fderiv ℝ φ z (e a)) x (e a) =
          fderiv ℝ (fderiv ℝ φ) x (e a) (e a) := by
      let E := ContinuousLinearMap.apply ℝ ℝ (e a)
      have h' := ((hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
      have hD : fderiv ℝ (fun z => fderiv ℝ φ z (e a)) x =
          E.comp (fderiv ℝ (fderiv ℝ φ) x) := (E.hasFDerivAt.comp x h').fderiv
      simp only [hD, ContinuousLinearMap.comp_apply, E, ContinuousLinearMap.apply_apply]
    have hLapCont : Continuous lap :=
      continuous_finsetSum _ (fun a _ =>
        (((hφ.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)).clm_apply
          continuous_const).clm_apply continuous_const)
    have hLapTs : tsupport lap ⊆ tsupport φ := by
      apply closure_minimal _ (isClosed_tsupport φ)
      intro x hx
      by_contra hxφ
      have hd : fderiv ℝ (fderiv ℝ φ) x = 0 :=
        fderiv_of_notMem_tsupport ℝ (fun hh => hxφ (tsupport_fderiv_subset ℝ hh))
      exact hx (by simp [lap, hd])
    have hLapC := hφc.of_isClosed_subset (isClosed_tsupport lap) hLapTs
    have hweakP (i : Fin k) :
        (∫ x in O, lap x • P i x) = ∫ x in O, φ x • S i x := by
      have h := weakPoisson_coordinate_smul_on_open (j i) Metric.isOpen_ball (hW i).1 (hF i)
      refine h ?_ φ hφ hφc hφO
      intro ψ hψ hψc hψO
      obtain ⟨_, _, hwB⟩ :=
        degree_one_height_weakPoisson_all hk hn hα hα₁ M i z f hz hzSup hzM hfFin hEq hw
      have hwO := weakPoisson_restrict_of_ae_eq (s := O) (t := B) (u := W i) (v := W i) (f := F i)
        Metric.isOpen_ball.measurableSet hOB Filter.EventuallyEq.rfl hwB ψ hψ hψc hψO
      simpa only [EuclideanSpace.basisFun_apply] using hwO
    simp_rw [hLap]
    change (∫ x in O, lap x • ∑ i, P i x) = ∫ x in O, φ x • H x
    rw [integral_smul_test_finsetSum hLapCont hLapC (hLapTs.trans hφO)
      (fun i => (hP i).continuousOn.locallyIntegrableOn Metric.isOpen_ball.measurableSet)]
    simp_rw [hweakP]
    rw [← integral_smul_test_finsetSum hφ.continuous hφc hφO hS]
    simp_rw [hHS]
  obtain ⟨hQ₂, hQsize, hQHolder⟩ :=
    hC d Q H (b * (M + A)) (K + 2 * b * A) (2 * K + 2 * b * A) hQ hQD hHM hHH hweak
  have hEnd : C * (b * (M + A) + (K + 2 * b * A) + (2 * K + 2 * b * A)) ≤
      C * (3 + 5 * (k : ℝ≥0)) * (M + A + K) := by
    rw [mul_assoc C (3 + 5 * (k : ℝ≥0)) (M + A + K)]
    apply mul_le_mul_of_nonneg_left _ zero_le
    change b * (M + A) + (K + 2 * b * A) + (2 * K + 2 * b * A) ≤ (3 + 5 * b) * (M + A + K)
    have hMA : M + A ≤ M + A + K := le_add_of_nonneg_right zero_le
    have hA : A ≤ M + A + K := (le_add_of_nonneg_left zero_le).trans hMA
    have hK : K ≤ M + A + K := le_add_of_nonneg_left zero_le
    have h2b : 2 * b * A ≤ 2 * b * (M + A + K) := mul_le_mul_of_nonneg_left hA zero_le
    have h2K : 2 * K ≤ 2 * (M + A + K) := mul_le_mul_of_nonneg_left hK zero_le
    calc
      _ ≤ b * (M + A + K) + ((M + A + K) + 2 * b * (M + A + K)) +
          (2 * (M + A + K) + 2 * b * (M + A + K)) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hMA zero_le) (add_le_add hK h2b))
          (add_le_add h2K h2b)
      _ = _ := by ring
  exact ⟨hQ₂, fun x hx => (hQsize x hx).trans (NNReal.coe_le_coe.mpr hEnd),
    hQHolder.mono_const hEnd, hQeq⟩

end Schauder
