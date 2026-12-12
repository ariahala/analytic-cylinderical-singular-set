import Schauder.Analysis.Calculus.LineIBPOnSupport

namespace Schauder

open MeasureTheory Set
open scoped BigOperators

/-- Sum directional weak identities on an integration domain containing
the test support. Each flux and line derivative need regularity only there. -/
theorem integral_smul_sum_lineDeriv_eq_neg_sum_of_tsupport_subset
    {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Ω s : Set E} (hΩs : Ω ⊆ s)
    (v : ι → E) (b db : ι → E → F) (q : E → F)
    (hb : ∀ i, ContinuousOn (b i) Ω) (hdb : ∀ i, ContinuousOn (db i) Ω)
    (hline : ∀ i x, x ∈ Ω → HasLineDerivAt ℝ (b i) (db i x) x (v i))
    (hq : ∀ x ∈ Ω, (∑ i, db i x) = q x)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ Ω) :
    (∫ x in s, φ x • q x ∂μ) =
      -(∫ x in s, (∑ i, fderiv ℝ φ x (v i) • b i x) ∂μ) := by
  let D (i : ι) (x : E) := φ x • db i x
  let A (i : ι) (x : E) := fderiv ℝ φ x (v i) • b i x
  have hDs (i : ι) : tsupport (D i) ⊆ tsupport φ :=
    tsupport_smul_subset_left φ (db i)
  have hAs (i : ι) : tsupport (A i) ⊆ tsupport φ :=
    (tsupport_smul_subset_left (fun x => fderiv ℝ φ x (v i)) (b i)).trans
      (tsupport_fderiv_apply_subset ℝ (v i))
  have hI {f : E → F} (hf : ContinuousOn f Ω) (hs : tsupport f ⊆ tsupport φ) :
      Integrable f μ :=
    (integrableOn_iff_integrable_of_support_subset ((subset_tsupport f).trans hs)).mp
      ((hf.mono hφΩ).integrableOn_compact hφc)
  have hDi (i : ι) : IntegrableOn (D i) s μ :=
    (hI (hφ.continuous.continuousOn.smul (hdb i)) (hDs i)).integrableOn
  have hAi (i : ι) : IntegrableOn (A i) s μ := by
    have hc : Continuous (fun x => fderiv ℝ φ x (v i)) :=
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (hI (hc.continuousOn.smul (hb i)) (hAs i)).integrableOn
  have hrestrict {f : E → F} (hs : tsupport f ⊆ tsupport φ) :
      (∫ x in s, f x ∂μ) = ∫ x, f x ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    exact image_eq_zero_of_notMem_tsupport
      (fun hsx => hx (hΩs (hφΩ (hs hsx))))
  have hdir (i : ι) : (∫ x in s, D i x ∂μ) = -(∫ x in s, A i x ∂μ) := by
    rw [hrestrict (hDs i), hrestrict (hAs i)]
    exact integral_smul_lineDeriv_eq_neg_fderiv_smul_of_tsupport_subset
      (μ := μ) (v i) (hb i) (hdb i) (hline i) hφ hφc hφΩ
  have heq (x : E) : φ x • q x = ∑ i, D i x := by
    by_cases hx : x ∈ tsupport φ
    · rw [← hq x (hφΩ hx), Finset.smul_sum]
    · have hzero : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [D, hzero, zero_smul, Finset.sum_const_zero]
  calc
    (∫ x in s, φ x • q x ∂μ) = ∫ x in s, ∑ i, D i x ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall heq)
    _ = ∑ i, ∫ x in s, D i x ∂μ :=
      integral_finsetSum _ (fun i _ => hDi i)
    _ = -(∑ i, ∫ x in s, A i x ∂μ) := by
      simp only [hdir, Finset.sum_neg_distrib]
    _ = -(∫ x in s, (∑ i, A i x) ∂μ) := by
      rw [integral_finsetSum _ (fun i _ => hAi i)]

end Schauder
