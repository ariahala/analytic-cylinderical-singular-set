import Schauder.Geometry.Link.Sobolev.LinkFullChartCoordinateJetCLM
import Schauder.Geometry.Link.Sobolev.LinkCompactCoordinateJetDerivativeCLM
import Schauder.Geometry.Link.Sobolev.LinkSmoothSobolevRealization
import TauCeti.Analysis.Sobolev.GraphStep.LocalCompactness

/-! Compact local restriction of first-order normal-section jets. -/

namespace Schauder

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- Smooth normal sections are dense in the angular Sobolev completion. -/
theorem denseRange_smoothLinkSobolev (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (s : ℕ) :
    DenseRange (smoothLinkSobolev A hsphere s) := by
  intro v
  have hv : v.val ∈ closure (smoothLinkJets A s) := by
    have h := v.property
    change v.val ∈ closure (↑(Submodule.span ℝ (smoothLinkJets A s)) : Set (LinkJetL2 A s)) at h
    rw [span_smoothLinkJets_eq A hsphere s] at h
    exact h
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨w, ⟨u, hu⟩, hw⟩ := Metric.mem_closure_iff.mp hv ε hε
  refine ⟨smoothLinkSobolev A hsphere s u, ⟨u, rfl⟩, ?_⟩
  change dist v.val (smoothLinkSobolev A hsphere s u).val < ε
  rwa [smoothLinkSobolev_eq_of_ae A hsphere u hu]

private theorem exists_chartValueFirstJetCLMs (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count)
    (U : Opens (Vec l)) (hUc : IsCompact (closure (U : Set (Vec l))))
    (hU : closure (U : Set (Vec l)) ⊆ (A.param i).source) :
    ∃ (P : LinkSobolev A 1 →L[ℝ] Lp (Vec d) 2 ((volume : Measure (Vec l)).restrict U))
      (D : LinkSobolev A 1 →L[ℝ]
        Lp (Vec l →L[ℝ] Vec d) 2 ((volume : Measure (Vec l)).restrict U)),
      (∀ u : SmoothNormalSection A,
        P (smoothLinkSobolev A hsphere 1 u) =ᵐ[(volume : Measure (Vec l)).restrict U]
          fun p => (u.val (A.param i p)).val) ∧
      (∀ u : SmoothNormalSection A,
        D (smoothLinkSobolev A hsphere 1 u) =ᵐ[(volume : Measure (Vec l)).restrict U]
          fderiv ℝ (fun p => (u.val (A.param i p)).val)) := by
  let μ : Measure (Vec l) := volume
  let K := closure (U : Set (Vec l))
  have hsub : μ.restrict U ≤ μ.restrict K :=
    Measure.restrict_mono_set μ subset_closure
  let R₀ : Lp (Vec d) 2 (μ.restrict K) →L[ℝ] Lp (Vec d) 2 (μ.restrict U) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by simpa only [one_smul] using hsub)
  let R₁ : Lp (Vec l →L[ℝ] Vec d) 2 (μ.restrict K) →L[ℝ]
      Lp (Vec l →L[ℝ] Vec d) 2 (μ.restrict U) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by simpa only [one_smul] using hsub)
  obtain ⟨P, hP⟩ := A.exists_fullChartCoordinateJetCLM hsphere (Nat.zero_le 1)
    i Fin.elim0 K hUc hU
  obtain ⟨D, hD⟩ := A.exists_compactCoordinateJetDerivativeCLM hsphere (j := 0) (s := 1)
    le_rfl i Fin.elim0 K hUc hU
  refine ⟨R₀.comp P, R₁.comp D, ?_, ?_⟩
  · intro u
    let v := smoothLinkSobolev A hsphere 1 u
    have h := hP v u (ae_smoothLinkSobolev A hsphere u)
    change P v =ᵐ[μ.restrict K] fun p => (u.val (A.param i p)).val at h
    change R₀ (P v) =ᵐ[μ.restrict U] fun p => (u.val (A.param i p)).val
    exact (Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _).trans (ae_mono hsub h)
  · intro u
    let v := smoothLinkSobolev A hsphere 1 u
    have h := hD v u (ae_smoothLinkSobolev A hsphere u)
    change D v =ᵐ[μ.restrict K] fderiv ℝ (fun p => (u.val (A.param i p)).val) at h
    change R₁ (D v) =ᵐ[μ.restrict U] fderiv ℝ (fun p => (u.val (A.param i p)).val)
    exact (Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _).trans (ae_mono hsub h)

/-- Chart values on a compactly contained open set depend compactly on first-order
angular Sobolev data when both chart value and derivative are controlled on a
larger open set with compact closure. -/
theorem LinkAtlas.exists_compact_chartValueCLM (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count)
    (U V : Opens (Vec l)) (hUc : IsCompact (closure (U : Set (Vec l))))
    (hU : closure (U : Set (Vec l)) ⊆ (A.param i).source)
    (hV : closure (V : Set (Vec l)) ⊆ (U : Set (Vec l))) :
    ∃ T : LinkSobolev A 1 →L[ℝ] Lp (Vec d) 2 ((volume : Measure (Vec l)).restrict V),
      IsCompactOperator T ∧ ∀ u : SmoothNormalSection A,
        ∀ᵐ p ∂((volume : Measure (Vec l)).restrict V),
          (T (smoothLinkSobolev A hsphere 1 u)) p = (u.val (A.param i p)).val := by
  let μ : Measure (Vec l) := volume
  let X := Lp (Vec d) 2 (μ.restrict U)
  let Y := Lp (Vec l →L[ℝ] Vec d) 2 (μ.restrict U)
  let base : X →L[ℝ] X := ContinuousLinearMap.id ℝ X
  let S := TauCeti.weakDerivStepSubmodule μ U 2 base
  obtain ⟨P, D, hP, hD⟩ := exists_chartValueFirstJetCLMs A hsphere i U hUc hU
  let J : LinkSobolev A 1 →L[ℝ] WithLp 2 (X × Y) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap.comp (P.prod D)
  have hJ (v : LinkSobolev A 1) : J v ∈ S := by
    refine (denseRange_smoothLinkSobolev A hsphere 1).induction_on v
      (S.isClosed.preimage J.continuous) ?_
    intro u
    apply (TauCeti.mem_weakDerivStepSubmodule_iff_hasWeakFDerivOn base _).2
    change TauCeti.HasWeakFDerivOn μ U (P (smoothLinkSobolev A hsphere 1 u))
      (D (smoothLinkSobolev A hsphere 1 u))
    have hf : ContDiffOn ℝ 1 (fun p => (u.val (A.param i p)).val) U :=
      (u.property i 1).mono (subset_closure.trans hU)
    exact (hf.hasWeakFDerivOn_fderiv.congr_ae (hP u).symm).congr_ae_deriv (hD u).symm
  let W := J.codRestrict S hJ
  let hVU : V ≤ U := subset_closure.trans hV
  let T := (TauCeti.WeakDerivStep.restrictBaseL base hVU).comp W
  have hVc : IsCompact (closure (V : Set (Vec l))) :=
    hUc.of_isClosed_subset isClosed_closure (hV.trans subset_closure)
  refine ⟨T, (TauCeti.WeakDerivStep.isCompactOperator_restrictBaseL base hVc hV).comp_clm W, ?_⟩
  intro u
  let v := smoothLinkSobolev A hsphere 1 u
  have hval : T v =ᵐ[μ.restrict V] P v :=
    TauCeti.WeakDerivStep.restrictBaseL_apply_ae base hVU (W v)
  exact hval.trans (ae_mono (Measure.restrict_mono_set _ hVU) (hP u))

end Schauder
