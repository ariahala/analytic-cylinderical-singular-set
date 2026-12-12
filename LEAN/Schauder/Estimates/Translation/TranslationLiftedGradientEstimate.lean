import Schauder.Estimates.Translation.TranslationLiftedPoisson
import Schauder.Estimates.Translation.TranslationRemainderFluxBounds
import Schauder.PDE.Radial.Flux.RadialFluxHolderWeak
import Schauder.PDE.Radial.Flux.RadialFluxChartTransport
import Schauder.PDE.Radial.Coordinates.FlatCartesianMetric
import Schauder.PDE.Interior.InteriorRepresentativeJetAgreement
import Schauder.PDE.Interior.Poisson.WeakPoissonRepresentativeRestriction

namespace Schauder

open MeasureTheory Set
open scoped BigOperators ContDiff Interval NNReal ENNReal

/-- The lifted translation remainder has an interior Hölder gradient
with constants independent of the target dimension. -/
theorem exists_translation_lifted_gradient_estimate
    (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) (α : ℝ≥0)
    (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C D : ℝ≥0, ∀ (m : ℕ) (hm : 1 ≤ m) (M K : ℝ≥0) (v g : Point n → Vec (k + m)),
    ContDiffOn ℝ 2 v (cylinder n 1) →
    (∀ p ∈ cylinder n 1, ‖v p‖ ≤ (M : ℝ)) →
    (∀ p ∈ cylinder n 1, translationOp k v p = p.1⁻¹ • g p) →
    cylHolder α 1 g ≤ (K : ℝ≥0∞) →
    (∀ y ∈ Metric.ball (0 : Vec n) 1, has_spine_value 1 g y 0) →
    (∀ p ∈ cylinder n 1, ‖g p‖ ≤ (K : ℝ) * p.1 ^ (α : ℝ)) →
    let L : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
    let B : Set (Vec (k + n)) := Metric.ball 0 1
    let O : Set (Vec (k + n)) := Metric.ball 0 (3 / 4)
    let u (x : Vec (k + n)) := v (‖(L x).1‖, (L x).2)
    let F (x : Vec (k + n)) := ‖(L x).1‖⁻¹ • g (‖(L x).1‖, (L x).2)
    let U := O \ {x | (L x).1 = 0}
    let A := C * (M + D * K + D * K)
    (∀ φ : Vec (k + n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ B →
      (∫ x in B, (∑ i : Fin (k + n), fderiv ℝ (fderiv ℝ φ) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) • u x) =
      ∫ x in B, φ x • F x) ∧
    IntegrableOn F B ∧
    ∃ V : Vec (k + n) → Vec (k + m),
      V =ᵐ[volume.restrict O] u ∧ EqOn V u U ∧ ContDiffOn ℝ 1 V O ∧
      (∀ x ∈ O, ‖V x‖ ≤ (M : ℝ)) ∧
      (∀ x ∈ O, ‖fderiv ℝ V x‖ ≤ (A : ℝ)) ∧
      HolderOnWith A α (fderiv ℝ V) O := by
  obtain ⟨C, hC⟩ := interior_schauder_weak_divergence (k + n) α (by omega) hα hα₁
  obtain ⟨D, hD⟩ := translation_remainder_radialFlux_bounds k n hk hn α hα hα₁
  refine ⟨C, D, ?_⟩
  intro m hm M K v g hv hbound hEq hg hsp hdec L B O u F U A
  let P : Set (Vec k × Vec n) := Metric.ball 0 1 ×ˢ Metric.ball 0 1
  let G (p : Vec k × Vec n) : Vec (k + m) := if p.1 = 0 then 0 else g (‖p.1‖, p.2)
  let Q (p : Vec k × Vec n) := ‖p.1‖⁻¹ • G p
  let J (i : Fin k) (p : Vec k × Vec n) :=
    (p.1 i / ‖p.1‖) • (∫ s in (0 : ℝ)..1, s ^ (k - 2) • g (s * ‖p.1‖, p.2))
  let J' : Fin (k + n) → Vec (k + n) → Vec (k + m) :=
    Fin.addCases (fun i x => J i (L x)) (fun _ _ => 0)
  have hQeq (x : Vec (k + n)) : Q (L x) = F x := by
    by_cases hx : (L x).1 = 0
    · simp [Q, G, F, hx]
    · simp only [Q, G, F, ite_eq_right hx]
  obtain ⟨hG, hGdecay, hprod⟩ := radialFlux_weak_divergence_of_cylHolder
    hk hα hα₁ g hg hsp hdec
  obtain ⟨hu, hM, hPoisson⟩ := translation_lifted_weakPoisson
    hk hn hα hα₁ M K v g hv hbound hEq hG hGdecay
  have hF : IntegrableOn F B := by
    refine (integrableOn_flatRadialLift_div_radius k n (k + m) (by omega)
      α hα hα₁ K G hG hGdecay).congr ?_
    exact Filter.Eventually.of_forall hQeq
  have hweakP (φ : Vec (k + n) → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hφc : HasCompactSupport φ) (hφB : tsupport φ ⊆ B) :
      (∫ x in B, (∑ i : Fin (k + n), fderiv ℝ (fderiv ℝ φ) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) • u x) =
      ∫ x in B, φ x • F x := by
    have hw := hPoisson φ hφ hφc hφB
    change (∫ x in B, (∑ i : Fin (k + n), fderiv ℝ (fderiv ℝ φ) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) • u x) =
      ∫ x in B, φ x • Q (L x) at hw
    simpa only [hQeq] using hw
  have hJP (i : Fin k) : HolderOnWith (D * K) α (J i) P ∧
      ∀ p ∈ P, ‖J i p‖ ≤ ((D * K : ℝ≥0) : ℝ) := by
    have hP : P = {p : Vec k × Vec n | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1} := by
      ext p
      simp only [P, mem_prod, mem_setOf, Metric.mem_ball, dist_zero_right]
    have he (p : Vec k × Vec n) :
        (if ‖p.1‖ = 0 then (0 : Vec (k + m)) else J i p) = J i p := by
      by_cases hp : ‖p.1‖ = 0
      · simp only [J, hp, div_zero, zero_smul, if_true]
      · rw [ite_eq_right hp]
    have heq : (fun p : Vec k × Vec n =>
        if ‖p.1‖ = 0 then (0 : Vec (k + m)) else J i p) = J i := funext he
    have h := hD m hm K g hg hsp i
    let Js : Vec k × Vec n → Vec (k + m) :=
      fun p => if ‖p.1‖ = 0 then 0 else J i p
    let Ds : Set (Vec k × Vec n) := {p | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1}
    change HolderOnWith (D * K) α Js Ds ∧ ∀ p ∈ Ds, ‖Js p‖ ≤ ((D * K : ℝ≥0) : ℝ) at h
    have hJs : Js = J i := heq
    have hDs : Ds = P := hP.symm
    rwa [hJs, hDs] at h
  have hJ' (i : Fin (k + n)) : HolderOnWith (D * K) α (J' i) B ∧
      ∀ x ∈ B, ‖J' i x‖ ≤ ((D * K : ℝ≥0) : ℝ) := by
    refine Fin.addCases (fun a => ?_) (fun j => ?_) i
    · refine ⟨?_, fun x hx => ?_⟩
      · have h := holderOnWith_comp_finAddEquivProd (k := k) (n := n) (Y := Vec (k + m))
            (f := J a) (C := D * K) (α := α) (R := 1) (hJP a).1
        change HolderOnWith (D * K) α (fun x => J a (L x)) B at h
        simpa only [J', Fin.addCases_left] using h
      · simpa only [J', Fin.addCases_left] using
          (hJP a).2 (L x) (mapsTo_finAddEquivProd_ball k n 1 hx)
    · simp only [J', Fin.addCases_right]
      refine ⟨?_, fun _ _ => by simpa only [norm_zero] using (D * K).coe_nonneg⟩
      intro x hx y hy
      simp only [edist_self, zero_le]
  have hsum (φ : Vec (k + n) → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hφc : HasCompactSupport φ) (hφB : tsupport φ ⊆ B) :
      (∫ x in B, φ x • F x) = -(∫ x in B, ∑ i : Fin (k + n),
        fderiv ℝ φ x (EuclideanSpace.single i 1) • J' i x) := by
    have h := radialFlux_weak_divergence_flat_of_product Q J hprod φ hφ hφc hφB
    change (∫ x in B, φ x • Q (L x)) = -(∫ x in B, ∑ i : Fin (k + n),
      fderiv ℝ φ x (EuclideanSpace.single i 1) • J' i x) at h
    simpa only [hQeq] using h
  let e (i : Fin (k + n)) := EuclideanSpace.basisFun (Fin (k + n)) ℝ i
  have hweak (φ : Vec (k + n) → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hφc : HasCompactSupport φ) (hφB : tsupport φ ⊆ B) :
      (∫ x in B, (∑ i : Fin (k + n), fderiv ℝ (fun z => fderiv ℝ φ z (e i)) x (e i)) • u x) =
        -∑ i : Fin (k + n), ∫ x in B, fderiv ℝ φ x (e i) • J' i x := by
    let d (i : Fin (k + n)) (x : Vec (k + n)) := fderiv ℝ φ x (e i) • J' i x
    have hi (i : Fin (k + n)) : IntegrableOn (d i) B := by
      have hs : tsupport (d i) ⊆ tsupport φ :=
        (tsupport_smul_subset_left (fun x => fderiv ℝ φ x (e i)) (J' i)).trans
          (tsupport_fderiv_apply_subset ℝ (e i))
      have hc : Continuous (fun x => fderiv ℝ φ x (e i)) :=
        (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
      have hd : ContinuousOn (d i) B := hc.continuousOn.smul ((hJ' i).1.continuousOn hα)
      exact ((integrableOn_iff_integrable_of_support_subset ((subset_tsupport (d i)).trans hs)).mp
        ((hd.mono hφB).integrableOn_compact hφc)).integrableOn
    have hmain := (hweakP φ hφ hφc hφB).trans (hsum φ hφ hφc hφB)
    rw [show (∫ x in B, ∑ i : Fin (k + n),
        fderiv ℝ φ x (EuclideanSpace.single i 1) • J' i x) =
      ∑ i : Fin (k + n), ∫ x in B, d i x by
        simpa only [d, e, EuclideanSpace.basisFun_apply] using
          (integral_finsetSum Finset.univ (fun i _ => hi i))] at hmain
    have hφAt (x : Vec (k + n)) (i : Fin (k + n)) :
        fderiv ℝ (fun z => fderiv ℝ φ z (e i)) x (e i) =
          fderiv ℝ (fderiv ℝ φ) x (e i) (e i) := by
      let E := ContinuousLinearMap.apply ℝ ℝ (e i)
      have h' := ((hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
      have hD : fderiv ℝ (fun z => fderiv ℝ φ z (e i)) x =
          E.comp (fderiv ℝ (fderiv ℝ φ) x) := (E.hasFDerivAt.comp x h').fderiv
      simp only [hD, ContinuousLinearMap.comp_apply, E, ContinuousLinearMap.apply_apply]
    simp_rw [hφAt]
    simpa only [e, EuclideanSpace.basisFun_apply, d] using hmain
  refine ⟨hweakP, hF, ?_⟩
  obtain ⟨V, hVu, hV, hVsize, hVholder⟩ :=
    hC (k + m) u J' M (D * K) (D * K) hu hM (fun i => (hJ' i).1) (fun i => (hJ' i).2) hweak
  have hU : IsOpen U := Metric.isOpen_ball.sdiff (isClosed_eq
    (L.continuous.fst) continuous_const)
  have hUB : U ⊆ B := fun x hx => Metric.ball_subset_ball (by norm_num) hx.1
  have huc : ContinuousOn u U :=
    ((flatRadialLift_contDiffOn_and_mem_cylinder (k := k) v hv).2.continuousOn).mono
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
