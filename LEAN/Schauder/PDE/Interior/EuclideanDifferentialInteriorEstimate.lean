import TauCeti.Analysis.Pseudodifferential.InteriorEstimate
import TauCeti.Analysis.Pseudodifferential.Symbol.Differential

/-!
# Schwartz input to a local differential elliptic estimate

This file specializes TauCeti's Bessel-potential interior estimate to Schwartz input for a
differential operator. The ellipticity inverse and the cutoff neighborhood are hypotheses: the
geometric work establishing them is intentionally kept separate from this functional-analytic
bridge.
-/

noncomputable section

open BesselPotentialSpace
open TopologicalSpace
open scoped LineDeriv SchwartzMap Topology

namespace Schauder

open TauCeti

variable {n : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  {m : ℝ} {a : Symbol n V W m}

/-- Schwartz specialization of TauCeti's local elliptic estimate, with the localized operator
written explicitly as the differential operator on Schwartz functions. `he` packages the
high-frequency left inverse near the cutoff support. -/
theorem exists_norm_smulLeftCLM_differential_le_of_eventually_comp_eq_id
    (ha : a.HasCompactSpatialSupport) {φ : 𝓢(CoordinateSpace n, ℂ)}
    (hφ : HasCompactSupport φ)
    {e : Symbol n W V (-m)} {R : ℝ}
    (he : ∀ᶠ x in 𝓝ˢ (tsupport φ), ∀ ξ, R ≤ ‖ξ‖ →
      e.coefficient (x, ξ) ∘L a.coefficient (x, ξ) = .id ℂ V)
    {r s : ℝ} (hrs : r ≤ s) :
    ∃ C, ∀ u : 𝓢(CoordinateSpace n, V),
      ‖smulLeftCLM s φ (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)‖ ≤
        C * (‖SchwartzMap.toBesselPotentialSpaceCLM (s - m) 2
          ((ha.hasCompactSupport_quantizeSchwartzValue u).toSchwartzMap
            (a.contDiff_quantizeSchwartzValue u))‖ +
          ‖BesselPotentialSpace.inclusion hrs
            (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)‖) := by
  obtain ⟨C, hC⟩ := Symbol.exists_norm_smulLeftCLM_le_of_eventually_comp_eq_id
    (a := a) ha hφ he hrs
  refine ⟨C, fun u => ?_⟩
  have h := hC (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)
  have hOp := ha.quantizeSobolev_toBesselPotentialSpaceCLM s u
  rw [hOp] at h
  simpa only [SchwartzMap.norm_toBesselPotentialSpaceCLM] using h

/-- Differential-symbol form of the local estimate. The Schwartz representative used in the
right-hand norm is compactly supported and smooth; the second conclusion identifies it pointwise
with the actual finite sum of coefficient-weighted derivatives. -/
theorem exists_norm_smulLeftCLM_ofDifferentialSymbol_le
    {ι : Type*} {k : ι → ℕ} (sset : Finset ι)
    {mD : ℕ} {a : Symbol n V W (mD : ℝ)}
    (v : ∀ i, Fin (k i) → CoordinateSpace n)
    (b : ι → CoordinateSpace n → V →L[ℂ] W)
    (hb : ∀ i ∈ sset, ContDiff ℝ (⊤ : ℕ∞) (b i))
    (hk : ∀ i ∈ sset, k i ≤ mD)
    {e : Symbol n W V (-(mD : ℝ))} {R : ℝ}
    (ha : a.HasCompactSpatialSupport)
    (hcoeff : a.coefficient =
      (ClassicalSymbol.ofDifferentialSymbol mD sset v b hb hk).toSymbol.coefficient)
    {φ : 𝓢(CoordinateSpace n, ℂ)} (hφ : HasCompactSupport φ)
    (he : ∀ᶠ x in 𝓝ˢ (tsupport φ), ∀ ξ, R ≤ ‖ξ‖ →
      e.coefficient (x, ξ) ∘L a.coefficient (x, ξ) = .id ℂ V)
    {r t : ℝ} (hrt : r ≤ t) :
    ∃ C, ∀ u : 𝓢(CoordinateSpace n, V),
      ‖smulLeftCLM t φ (SchwartzMap.toBesselPotentialSpaceCLM t 2 u)‖ ≤
        C * (‖SchwartzMap.toBesselPotentialSpaceCLM (t - (mD : ℝ)) 2
          ((ha.hasCompactSupport_quantizeSchwartzValue u).toSchwartzMap
            (a.contDiff_quantizeSchwartzValue u))‖ +
          ‖BesselPotentialSpace.inclusion hrt
            (SchwartzMap.toBesselPotentialSpaceCLM t 2 u)‖) ∧
        ∀ x, ((ha.hasCompactSupport_quantizeSchwartzValue u).toSchwartzMap
          (a.contDiff_quantizeSchwartzValue u)) x =
          ∑ i ∈ sset, b i x (∂^{v i} u x) := by
  obtain ⟨C, hC⟩ := exists_norm_smulLeftCLM_differential_le_of_eventually_comp_eq_id
    (a := a) ha hφ he hrt
  refine ⟨C, fun u => ?_⟩
  have hsymbol := ClassicalSymbol.quantizeSchwartzValue_ofDifferentialSymbol
    (m := mD) (s := sset) (v := v) (b := b) (hb := hb) (hk := hk) u
  have hcoeff' : a.coefficient =
      (ClassicalSymbol.ofDifferentialSymbol mD sset v b hb hk).toSymbol.coefficient := hcoeff
  refine ⟨hC u, ?_⟩
  intro x
  change quantizeSchwartzValue a.coefficient u x = _
  rw [hcoeff']
  exact hsymbol x

end Schauder

end
