import Schauder.Estimates.Translation.DimensionOne.RadialReflection
import Schauder.Estimates.DegreeOne.Reduction.DegreeOneFlatChartLaplacian
import Schauder.Estimates.Translation.TranslationJetLinearity
import Schauder.PDE.Radial.Lifting.FlatRadialLiftLaplacian

/-! The even lift of the dimension-one translation equation is weakly Poisson. -/

namespace Schauder

open Filter MeasureTheory Set
open scoped ContDiff BigOperators Topology

private theorem translationOp_one_reflect {g : Point n → ℝ} (hg : ContDiff ℝ 2 g)
    (p : Point n) :
    translationOp 1 (g ∘ reflectRadial n) p =
      translationOp 1 g (reflectRadial n p) := by
  let R := reflectRadial n
  let T := R.toContinuousLinearMap
  have hgR : ContDiff ℝ 2 (g ∘ R) := hg.comp T.contDiff
  have hchain (a b : Point n) :
      dirDeriv a (dirDeriv b (g ∘ R)) p =
        dirDeriv (T a) (dirDeriv (T b) g) (R p) := by
    rw [dirDeriv_dirDeriv_eq_secondFDeriv (hgR.contDiffAt (x := p)),
      dirDeriv_dirDeriv_eq_secondFDeriv (hg.contDiffAt (x := R p))]
    change fderiv ℝ (fderiv ℝ (g ∘ T)) p a b =
      fderiv ℝ (fderiv ℝ g) (T p) (T a) (T b)
    exact fderiv_fderiv_comp_clm_apply_of_contDiffAt T g p a b hg.contDiffAt
  have hrad : T (radialDir n) = -radialDir n := by simp [T, R, radialDir]
  have htan (i : Fin n) : T (tangentDir i) = tangentDir i := by simp [T, R, tangentDir]
  have hrr : dirDeriv (radialDir n) (dirDeriv (radialDir n) (g ∘ R)) p =
      dirDeriv (radialDir n) (dirDeriv (radialDir n) g) (R p) := by
    rw [hchain, hrad]
    simp only [dirDeriv_dirDeriv_eq_secondFDeriv (hg.contDiffAt (x := R p)),
      map_neg, neg_apply, neg_neg]
  have htt (i : Fin n) : dirDeriv (tangentDir i) (dirDeriv (tangentDir i) (g ∘ R)) p =
      dirDeriv (tangentDir i) (dirDeriv (tangentDir i) g) (R p) := by
    rw [hchain, htan]
  change translationOp 1 (g ∘ R) p = translationOp 1 g (R p)
  simp only [translationOp, Nat.cast_one, sub_self, zero_div, zero_smul, add_zero, hrr, htt]

private theorem translationOp_one_add {g h : Point n → ℝ} (hg : ContDiff ℝ 2 g)
    (hh : ContDiff ℝ 2 h) (p : Point n) :
    translationOp 1 (g + h) p = translationOp 1 g p + translationOp 1 h p := by
  have h₂ (a : Point n) : dirDeriv a (dirDeriv a (g + h)) p =
      dirDeriv a (dirDeriv a g) p + dirDeriv a (dirDeriv a h) p := by
    have he : dirDeriv a (g + h) =ᶠ[𝓝 p] dirDeriv a g + dirDeriv a h := by
      filter_upwards [hg.contDiffAt.eventually (x := p) (by decide),
        hh.contDiffAt.eventually (x := p) (by decide)] with q hqg hqh
      change fderiv ℝ (g + h) q a = fderiv ℝ g q a + fderiv ℝ h q a
      rw [fderiv_add (hqg.differentiableAt (by decide)) (hqh.differentiableAt (by decide)),
        add_apply]
    have hdr {u : Point n → ℝ} (hu : ContDiffAt ℝ 2 u p) :
        DifferentiableAt ℝ (dirDeriv a u) p :=
      ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by decide)
    change fderiv ℝ (dirDeriv a (g + h)) p a =
      fderiv ℝ (dirDeriv a g) p a + fderiv ℝ (dirDeriv a h) p a
    rw [he.fderiv_eq, fderiv_add (hdr hg.contDiffAt) (hdr hh.contDiffAt), add_apply]
  simp only [translationOp, Nat.cast_one, sub_self, zero_div, zero_smul, add_zero, h₂,
    Finset.sum_add_distrib]
  abel

private theorem integrableOn_doubledUnit_test_smul {g : Point n → ℝ}
    (hg : Continuous g) {u : Point n → Vec d}
    (hu : IntegrableOn u (doubledUnit n : Set (Point n))) :
    IntegrableOn (fun p => g p • u p) (doubledUnit n : Set (Point n)) := by
  let K : Set (Point n) := Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall 0 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine hu.bdd_smul M hg.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (doubledUnit n).isOpen.measurableSet] with p hp
  exact hM p ⟨⟨hp.1.1.le, hp.1.2.le⟩, Metric.ball_subset_closedBall hp.2⟩

private theorem continuous_translationOp_one {g : Point n → ℝ} (hg : ContDiff ℝ 2 g) :
    Continuous (translationOp 1 g) := by
  have hsecond : Continuous (fderiv ℝ (fderiv ℝ g)) :=
    ((hg.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous
  have hEval (v : Point n) :
      Continuous (fun p => fderiv ℝ (fderiv ℝ g) p v v) :=
    (hsecond.clm_apply continuous_const).clm_apply continuous_const
  have heq : translationOp 1 g = fun p =>
      fderiv ℝ (fderiv ℝ g) p (radialDir n) (radialDir n) +
        ∑ i : Fin n, fderiv ℝ (fderiv ℝ g) p (tangentDir i) (tangentDir i) := by
    funext p
    simp only [translationOp, Nat.cast_one, sub_self, zero_div, zero_smul, add_zero,
      dirDeriv_dirDeriv_eq_secondFDeriv (hg.contDiffAt (x := p))]
  rw [heq]
  exact (hEval (radialDir n)).add (continuous_finsetSum _ (fun i _ => hEval (tangentDir i)))

/-- The full weak identity on the doubled cylinder follows by testing the
given half-cylinder equation against the sum of a test and its reflection. -/
theorem translation_one_even_weakPoisson_on_doubledUnit {z f : Point n → Vec d}
    (hw : translation_weak 1 z f) :
    let D : Set (Point n) := doubledUnit n
    let U (p : Point n) := z (|p.1|, p.2)
    let F (p : Point n) := |p.1|⁻¹ • f (|p.1|, p.2)
    IntegrableOn U D → IntegrableOn F D →
    ∀ (φ : TestFunction (doubledUnit n) ℝ ⊤),
      (∫ p in D, translationOp 1 (fun q => φ q) p • U p) =
        ∫ p in D, φ p • F p := by
  intro D U F hU hF φ
  let R := reflectRadial n
  let g : Point n → ℝ := φ
  let gR : Point n → ℝ := g ∘ R
  let ψ := g + gR
  have hg : ContDiff ℝ ∞ g := φ.contDiff
  have hgR : ContDiff ℝ ∞ gR := hg.comp R.toContinuousLinearMap.contDiff
  have hψ : ContDiff ℝ ∞ ψ := hg.add hgR
  have hRR (p : Point n) : R (R p) = p := by simp [R]
  have hRsupp : tsupport gR = R ⁻¹' tsupport g := by
    exact tsupport_comp_eq_preimage g R.toHomeomorph
  have hψsupp : tsupport ψ ⊆ D := by
    have hsub : tsupport ψ ⊆ tsupport g ∪ tsupport gR := tsupport_add g gR
    apply hsub.trans (union_subset φ.tsupport_subset ?_)
    rw [hRsupp]
    intro p hp
    have hh := reflectRadial_mem_doubledUnit (φ.tsupport_subset hp)
    change R (R p) ∈ D at hh
    rwa [hRR] at hh
  let Ψ : TestFunction (doubledUnit n) ℝ ⊤ :=
    ⟨ψ, hψ, φ.hasCompactSupport.add (φ.hasCompactSupport.comp_homeomorph R.toHomeomorph), hψsupp⟩
  have hΨ (p : Point n) : Ψ (-p.1, p.2) = Ψ p := by
    change g (R p) + g (R (R p)) = g p + g (R p)
    rw [hRR, add_comm]
  have hg₂ : ContDiff ℝ 2 g := hg.of_le (by simp)
  have hgR₂ : ContDiff ℝ 2 gR := hgR.of_le (by simp)
  have hψ₂ : ContDiff ℝ 2 ψ := hψ.of_le (by simp)
  have hOp := translationOp_one_add hg₂ hgR₂
  have hG := integrableOn_doubledUnit_test_smul (continuous_translationOp_one hg₂) hU
  have hH := integrableOn_doubledUnit_test_smul hg.continuous hF
  rw [integral_doubledUnit_eq_integral_reflect _ hG, integral_doubledUnit_eq_integral_reflect _ hH]
  let P := cylinder n 1
  have hPm : MeasurableSet P := (isOpen_Ioo.prod Metric.isOpen_ball).measurableSet
  have hPD : P ⊆ D := fun _ hp => ⟨⟨by linarith only [hp.1.1], hp.1.2⟩, hp.2⟩
  have hleft (p : Point n) (hp : p ∈ P) :
      translationOp 1 g p • U p + translationOp 1 g (R p) • U (R p) =
        translationOp 1 ψ p • z p := by
    have hr := abs_of_pos hp.1.1
    simp only [U, R, reflectRadial_apply, abs_neg, hr, Prod.eta,
      hOp p, translationOp_one_reflect hg₂, add_smul, gR, ψ]
  have hright (p : Point n) (hp : p ∈ P) :
      g p • F p + g (R p) • F (R p) = ψ p • (p.1⁻¹ • f p) := by
    simp only [F, R, reflectRadial_apply, abs_neg, abs_of_pos hp.1.1,
      Prod.eta, ψ, gR, Pi.add_apply, Function.comp_apply, add_smul]
  rw [setIntegral_congr_fun hPm hleft, setIntegral_congr_fun hPm hright]
  have hL := (integrableOn_doubledUnit_test_smul (continuous_translationOp_one hψ₂) hU).mono_set hPD
  have hR := (integrableOn_doubledUnit_test_smul hψ.continuous hF).mono_set hPD
  have hUL : IntegrableOn (fun p => translationOp 1 ψ p • z p) P :=
    hL.congr (by
      filter_upwards [ae_restrict_mem hPm] with p hp
      simp only [U, abs_of_pos hp.1.1, Prod.eta])
  have hFR : IntegrableOn (fun p => ψ p • p.1⁻¹ • f p) P :=
    hR.congr (by
      filter_upwards [ae_restrict_mem hPm] with p hp
      simp only [F, abs_of_pos hp.1.1, Prod.eta])
  apply PiLp.ext
  intro i
  let J : Vec d →L[ℝ] ℝ := EuclideanSpace.proj i
  change J (∫ p in P, translationOp 1 ψ p • z p) =
    J (∫ p in P, ψ p • p.1⁻¹ • f p)
  rw [← J.integral_comp_comm hUL, ← J.integral_comp_comm hFR]
  have h := hw Ψ hΨ i
  change (∫ p in P, z p i * translationOp 1 ψ p * p.1 ^ ((1 : ℤ) - 1)) =
    ∫ p in P, f p i * ψ p * p.1 ^ ((1 : ℤ) - 2) at h
  norm_num at h
  have hJ (v : Vec d) : J v = v i := rfl
  simpa only [Function.comp_apply, map_smul, hJ,
    PiLp.smul_apply, smul_eq_mul, mul_left_comm, mul_comm, mul_assoc] using h

end Schauder
