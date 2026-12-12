import Schauder.Estimates.DegreeOne.Reduction.DegreeOneCompatibility
import Schauder.Estimates.DegreeOne.Height.DegreeOneHeightWeakPoisson
import Schauder.Estimates.DegreeOne.Height.DegreeOneHeightOneData
import Schauder.Estimates.DegreeOne.Height.DegreeOneHeightFlatVectorOne
import Schauder.Estimates.Translation.Trace.GradientSpineTrace
import Schauder.PDE.Radial.Coordinates.FlatCartesianMetric
import Schauder.PDE.Radial.Flux.RadialFluxHolderWeak
import Schauder.Estimates.Translation.Forcing.ForcingTraceRegularization

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology RealInnerProductSpace

theorem degree_one_height_weakPoisson_all :
∀ {k n d : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1) (M : ℝ≥0) (i : Fin k)
    (z f : Point n → Vec d), ContDiffOn ℝ 2 z (cylinder n 1) → cylSup 1 z < ⊤ →
    (∀ p ∈ cylinder n 1, ‖p.1 • z p‖ ≤ (M : ℝ)) → cylHolder α 1 f < ⊤ →
    (∀ p ∈ cylinder n 1, degreeOneOp k z p = (p.1 ^ 2)⁻¹ • f p) →
    degree_one_weak k z f →
    let L : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
    let B : Set (Vec (k + n)) := Metric.ball 0 1
    let W (x : Vec (k + n)) : Vec d := (L x).1 i • z (‖(L x).1‖, (L x).2)
    let F (x : Vec (k + n)) : Vec d :=
      ((L x).1 i / ‖(L x).1‖ ^ 2) • f (‖(L x).1‖, (L x).2)
    AEStronglyMeasurable W (volume.restrict B) ∧
    (∀ᵐ x ∂volume.restrict B, ‖W x‖ ≤ (M : ℝ)) ∧
    ∀ φ : Vec (k + n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
      (∫ x in B, (∑ j : Fin (k + n), fderiv ℝ (fderiv ℝ φ) x
        (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)) • W x) =
      ∫ x in B, φ x • F x := by
  intro k n d hk hn α hα hα₁ M i z f hz hzSup hzBound hf hEq hw L B W F
  have htrace := degree_one_forcing_zero_spine hk hn hα hα₁ hz hzSup hf hEq hw
  have hfcont : ContinuousOn f (cylinder n 1) :=
    (uniformContinuousOn_of_cylHolder hα hf).continuousOn
  let K : ℝ≥0 := (cylHolder α 1 f).toNNReal
  have hdecay (p : Point n) (hp : p ∈ cylinder n 1) :
      ‖f p‖ ≤ (K : ℝ) * p.1 ^ (α : ℝ) := by
    let l := 𝓝[cylinder n 1] (0, p.2)
    have hclosure : (0, p.2) ∈ closure (cylinder n 1) := by
      rw [cylinder, closure_prod_eq, closure_Ioo (ne_of_lt (zero_lt_one : (0 : ℝ) < 1))]
      exact ⟨⟨le_rfl, zero_le_one⟩, subset_closure hp.2⟩
    letI : NeBot l := mem_closure_iff_nhdsWithin_neBot.mp hclosure
    have ht : Tendsto f l (𝓝 (0 : Vec d)) := htrace p.2 hp.2
    have hleft : Tendsto (fun q => ‖f p - f q‖) l (𝓝 ‖f p‖) := by
      simpa only [sub_zero] using
        (((tendsto_const_nhds : Tendsto (fun _ : Point n => f p) l (𝓝 (f p))).sub ht).norm)
    have hcont : Continuous (jointDist p) := by
      unfold jointDist
      fun_prop
    have hp₀ : 0 < p.1 := hp.1.1
    have hdist : jointDist p (0, p.2) = p.1 := by
      simp only [jointDist, sub_zero, sub_self, norm_zero, add_zero, abs_of_pos hp₀]
    have hright :
        Tendsto (fun q => (K : ℝ) * jointDist p q ^ (α : ℝ)) l
          (𝓝 ((K : ℝ) * jointDist p (0, p.2) ^ (α : ℝ))) :=
      (continuous_const.continuousAt.mul
        (hcont.continuousAt.rpow_const (Or.inr α.coe_nonneg))).continuousWithinAt
    rw [hdist] at hright
    apply le_of_tendsto_of_tendsto hleft hright
    filter_upwards [self_mem_nhdsWithin (s := cylinder n 1) (a := (0, p.2))] with q hq
    simpa only [K, ENNReal.coe_toNNReal_eq_toReal] using
      norm_sub_le_cylHolder_mul_on hf hp hq

  by_cases hk₁ : k = 1
  · subst k
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    let P : Vec 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
    let A : Vec (1 + n) ≃L[ℝ] Point n :=
      L.trans (P.prodCongr (ContinuousLinearEquiv.refl ℝ (Vec n)))
    let D : Set (Point n) := doubledUnit n
    let W₁ (p : Point n) : Vec d := p.1 • z (|p.1|, p.2)
    let F₁ (p : Point n) : Vec d := p.1⁻¹ • f (|p.1|, p.2)
    obtain ⟨hW₁, hF₁, hW₁bound⟩ :=
      degree_one_height_one_integrable_data hα hα₁ M K z f
        hz.continuousOn hfcont hzBound hdecay
    obtain ⟨hAvol, hA, hAnorm, hAB, _, _⟩ := degree_one_flatChart_properties n
    change MeasurePreserving A at hAvol
    change MapsTo A B D at hAB
    have hA₁ (x : Vec (1 + n)) : (A x).1 = (L x).1 0 := by
      change (A x).1 = (L x).1 0
      first | rfl | rw [hA]
    have hA₂ (x : Vec (1 + n)) : (A x).2 = (L x).2 := by
      change (A x).2 = (L x).2
      rw [hA]
    have hWeq : W = fun x => W₁ (A x) := by
      funext x
      change (L x).1 0 • z (‖(L x).1‖, (L x).2) =
        (A x).1 • z (|(A x).1|, (A x).2)
      rw [hAnorm x, hA₁ x, hA₂ x]
    have hscalar (t : ℝ) : t / |t| ^ 2 = t⁻¹ := by
      rw [sq_abs]
      by_cases ht : t = 0
      · rw [ht, inv_zero, zero_div]
      · apply (div_eq_iff (pow_ne_zero 2 ht)).2
        rw [pow_two, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]
    have hFeq : F = fun x => F₁ (A x) := by
      funext x
      change ((L x).1 0 / ‖(L x).1‖ ^ 2) • f (‖(L x).1‖, (L x).2) =
        (A x).1⁻¹ • f (|(A x).1|, (A x).2)
      rw [← hAnorm x, ← hA₁ x, ← hA₂ x, hscalar]
    have hDm : MeasurableSet D := (doubledUnit n).isOpen.measurableSet
    have hAC : MeasurePreserving A (volume.restrict (A ⁻¹' D)) (volume.restrict D) :=
      hAvol.restrict_preimage hDm
    have hAemb : MeasurableEmbedding A := A.toHomeomorph.measurableEmbedding
    have hWpre : IntegrableOn (W₁ ∘ A) (A ⁻¹' D) := by
      change Integrable (W₁ ∘ A) (volume.restrict (A ⁻¹' D))
      exact (hAC.integrable_comp_emb hAemb).2 hW₁
    have hWball : IntegrableOn (W₁ ∘ A) B := hWpre.mono_set hAB
    have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
    rw [hWeq, hFeq]
    refine ⟨hWball.aestronglyMeasurable, ?_, ?_⟩
    · filter_upwards [ae_restrict_mem hBm] with x hx
      exact hW₁bound (A x) (hAB hx)
    · exact degree_one_height_vector_weak_one_on_flat_ball hw hW₁ hF₁
  · have hk₂ : 2 ≤ k := by omega
    let D : Set (Vec k × Vec n) := Metric.ball 0 1 ×ˢ Metric.ball 0 1
    let U : Set (Vec k × Vec n) := D \ {p | p.1 = 0}
    let T (p : Vec k × Vec n) : Point n := (‖p.1‖, p.2)
    let G (p : Vec k × Vec n) : Vec d := if p.1 = 0 then 0 else f (T p)
    have hT : Continuous T := continuous_fst.norm.prodMk continuous_snd
    have hTmem : MapsTo T U (cylinder n 1) := by
      intro p hp
      have hr : ‖p.1‖ < 1 := by
        simpa only [Metric.mem_ball, dist_zero_right] using hp.1.1
      exact ⟨⟨norm_pos_iff.mpr hp.2, hr⟩, hp.1.2⟩
    have hGcont : ContinuousOn G U := by
      refine (hfcont.comp hT.continuousOn hTmem).congr ?_
      intro p hp
      have hp₀ : p.1 ≠ 0 := hp.2
      change (if p.1 = 0 then 0 else f (T p)) = f (T p)
      exact if_neg hp₀
    have hDm : MeasurableSet D :=
      (Metric.isOpen_ball.prod Metric.isOpen_ball).measurableSet
    have hUm : MeasurableSet U :=
      hDm.diff (isClosed_eq continuous_fst continuous_const).measurableSet
    have hGm : AEStronglyMeasurable G (volume.restrict D) := by
      have hInd : AEStronglyMeasurable (U.indicator G) (volume : Measure (Vec k × Vec n)) :=
        (aestronglyMeasurable_indicator_iff hUm).2 (hGcont.aestronglyMeasurable hUm)
      refine (hInd.mono_ac Measure.restrict_le_self.absolutelyContinuous).congr ?_
      filter_upwards [ae_restrict_mem hDm] with p hp
      by_cases hp₀ : p.1 = 0
      · have hpU : p ∉ U := fun hu => hu.2 hp₀
        simp only [indicator_of_notMem hpU, G, if_pos hp₀]
      · exact indicator_of_mem (show p ∈ U from ⟨hp, hp₀⟩) G
    have hGdecay (p : Vec k × Vec n) (hp : p ∈ D) (hp₀ : p.1 ≠ 0) :
        ‖G p‖ ≤ (K : ℝ) * ‖p.1‖ ^ (α : ℝ) := by
      simpa only [G, if_neg hp₀] using hdecay (T p) (hTmem ⟨hp, hp₀⟩)
    let F₀ (x : Vec (k + n)) : Vec d :=
      ((L x).1 i / ‖(L x).1‖ ^ 2) • G (L x)
    have hFeq : F₀ = F := by
      funext x
      by_cases hx : (L x).1 = 0
      · simp only [F₀, F, hx, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
          div_zero, zero_smul]
      · simp only [F₀, F, G, T, if_neg hx]
    rw [← hFeq]
    exact degree_one_height_weakPoisson hk₂ hα hα₁ M K i z f hz hzBound hEq hGm hGdecay

end Schauder
