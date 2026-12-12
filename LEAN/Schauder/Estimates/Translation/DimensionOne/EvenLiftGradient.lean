import Schauder.Estimates.Translation.DimensionOne.EvenFlatLift
import Schauder.Estimates.Translation.DimensionOne.EvenFlux
import Schauder.Estimates.Translation.TranslationLiftedGradientEstimate

/-! Interior gradient estimate for the even dimension-one lift. -/

namespace Schauder

open MeasureTheory Set
open scoped BigOperators ContDiff Interval NNReal ENNReal

/-- The even lift has a Hölder gradient, using its weak equation on the
whole flat ball and the reflected flux columns. -/
theorem exists_translation_one_lifted_gradient
    (n : ℕ) (hn : 1 ≤ n) (α : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C D : ℝ≥0, ∀ (d : ℕ) (M K : ℝ≥0) (v g : Point n → Vec d),
    ContDiffOn ℝ 2 v (cylinder n 1) →
    (∀ p ∈ cylinder n 1, ‖v p‖ ≤ (M : ℝ)) →
    translation_weak 1 v g →
    cylHolder α 1 g ≤ (K : ℝ≥0∞) →
    (∀ p ∈ cylinder n 1, ‖g p‖ ≤ (K : ℝ) * p.1 ^ (α : ℝ)) →
    let L : Vec (1 + n) ≃L[ℝ] Vec 1 × Vec n := EuclideanSpace.finAddEquivProd
    let B : Set (Vec (1 + n)) := Metric.ball 0 1
    let O : Set (Vec (1 + n)) := Metric.ball 0 (3 / 4)
    let u (x : Vec (1 + n)) := v (‖(L x).1‖, (L x).2)
    let F (x : Vec (1 + n)) := ‖(L x).1‖⁻¹ • g (‖(L x).1‖, (L x).2)
    let U := O \ {x | (L x).1 = 0}
    let A := C * (M + D * K + D * K)
    (∀ φ : Vec (1 + n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ B →
      (∫ x in B, (∑ i : Fin (1 + n), fderiv ℝ (fderiv ℝ φ) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) • u x) =
      ∫ x in B, φ x • F x) ∧
    IntegrableOn F B ∧
    ∃ V : Vec (1 + n) → Vec d,
      V =ᵐ[volume.restrict O] u ∧ EqOn V u U ∧ ContDiffOn ℝ 1 V O ∧
      (∀ x ∈ O, ‖V x‖ ≤ (M : ℝ)) ∧
      (∀ x ∈ O, ‖fderiv ℝ V x‖ ≤ (A : ℝ)) ∧
      HolderOnWith A α (fderiv ℝ V) O := by
  obtain ⟨C, hC⟩ := interior_schauder_weak_divergence (1 + n) α (by omega) hα hα₁
  obtain ⟨D, hD⟩ := exists_translation_flux_one_flat n α hα hα₁
  refine ⟨C, D, ?_⟩
  intro d M K v g hv hbound hw hg hdec L B O u F U A
  have hgcont : ContinuousOn g (cylinder n 1) :=
    (uniformContinuousOn_of_cylHolder hα (hg.trans_lt (by simp))).continuousOn
  obtain ⟨hu, hM, hF, hPoisson⟩ :=
    translation_one_flat_weakPoisson hα hα₁ M K v g hv.continuousOn hgcont hbound hdec hw
  obtain ⟨J, hJ, hsum⟩ := hD d K g hg hdec
  let e (i : Fin (1 + n)) := EuclideanSpace.basisFun (Fin (1 + n)) ℝ i
  have hweak (φ : Vec (1 + n) → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hφc : HasCompactSupport φ) (hφB : tsupport φ ⊆ B) :
      (∫ x in B, (∑ i : Fin (1 + n), fderiv ℝ (fun z => fderiv ℝ φ z (e i)) x (e i)) • u x) =
        -∑ i : Fin (1 + n), ∫ x in B, fderiv ℝ φ x (e i) • J i x := by
    let d (i : Fin (1 + n)) (x : Vec (1 + n)) := fderiv ℝ φ x (e i) • J i x
    have hi (i : Fin (1 + n)) : IntegrableOn (d i) B := by
      have hs : tsupport (d i) ⊆ tsupport φ :=
        (tsupport_smul_subset_left (fun x => fderiv ℝ φ x (e i)) (J i)).trans
          (tsupport_fderiv_apply_subset ℝ (e i))
      have hc : Continuous (fun x => fderiv ℝ φ x (e i)) :=
        (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
      have hd : ContinuousOn (d i) B := hc.continuousOn.smul ((hJ i).1.continuousOn hα)
      exact ((integrableOn_iff_integrable_of_support_subset ((subset_tsupport (d i)).trans hs)).mp
        ((hd.mono hφB).integrableOn_compact hφc)).integrableOn
    have hmain := (hPoisson φ hφ hφc hφB).trans (hsum φ hφ hφc hφB)
    rw [show (∫ x in B, ∑ i : Fin (1 + n),
        fderiv ℝ φ x (EuclideanSpace.single i 1) • J i x) =
      ∑ i : Fin (1 + n), ∫ x in B, d i x by
        simpa only [d, e, EuclideanSpace.basisFun_apply] using
          (integral_finsetSum Finset.univ (fun i _ => hi i))] at hmain
    have hφAt (x : Vec (1 + n)) (i : Fin (1 + n)) :
        fderiv ℝ (fun z => fderiv ℝ φ z (e i)) x (e i) =
          fderiv ℝ (fderiv ℝ φ) x (e i) (e i) := by
      let E := ContinuousLinearMap.apply ℝ ℝ (e i)
      have h' := ((hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
      have hD : fderiv ℝ (fun z => fderiv ℝ φ z (e i)) x =
          E.comp (fderiv ℝ (fderiv ℝ φ) x) := (E.hasFDerivAt.comp x h').fderiv
      simp only [hD, ContinuousLinearMap.comp_apply, E, ContinuousLinearMap.apply_apply]
    simp_rw [hφAt]
    simpa only [e, EuclideanSpace.basisFun_apply, d] using hmain
  refine ⟨hPoisson, hF, ?_⟩
  obtain ⟨V, hVu, hV, hVsize, hVholder⟩ :=
    hC d u J M (D * K) (D * K) hu hM (fun i => (hJ i).1) (fun i => (hJ i).2) hweak
  have hU : IsOpen U := Metric.isOpen_ball.sdiff (isClosed_eq
    (L.continuous.fst) continuous_const)
  have hUB : U ⊆ B := fun x hx => Metric.ball_subset_ball (by norm_num) hx.1
  have huc : ContinuousOn u U :=
    ((flatRadialLift_contDiffOn_and_mem_cylinder (k := 1) v hv).2.continuousOn).mono
      (fun x hx => ⟨hUB hx, hx.2⟩)
  have hE := (eqOn_jets_of_ae_eq_on_open_subset Metric.isOpen_ball.measurableSet
    hU sdiff_subset hVu (hV.continuousOn.mono sdiff_subset) huc).1
  have hVM : ∀ x ∈ O, ‖V x‖ ≤ (M : ℝ) := by
    refine norm_le_of_ae_norm_le_on_open (s := O) (u := V) (M := (M : ℝ))
      Metric.isOpen_ball hV.continuousOn ?_
    filter_upwards [hVu, ae_restrict_of_ae_restrict_of_subset
      (Metric.ball_subset_ball (by norm_num : (3 / 4 : ℝ) ≤ 1)) hM] with x hx hxM
    rwa [hx]
  exact ⟨V, hVu, hE, hV, hVM, hVsize, hVholder⟩

end Schauder
