import Schauder.PDE.Interior.InteriorWeakDivergenceAECongruence
import Schauder.PDE.Interior.InteriorZeroExtensionTests
import Schauder.PDE.Interior.WeakDivergenceCutoffIdentity

namespace Schauder

open MeasureTheory Set
open scoped BigOperators ContDiff

/-- The localized zero extension satisfies the cutoff equation against all
smooth compactly supported whole-space tests. -/
theorem weakDivergence_interiorCutoff_global_tests
    {n m : ℕ} {U : Vec n → Vec m} {A : Fin n → Vec n → Vec m}
    (hweak : UnitBallWeakDivergence U A) :
    let Ω : Set (Vec n) := Metric.ball 0 1
    let U₀ : Vec n → Vec m := Ω.indicator U
    let A₀ (i : Fin n) : Vec n → Vec m := Ω.indicator (A i)
    Integrable U₀ → (∀ i, Integrable (A₀ i)) →
    ∀ χ : Vec n → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ω →
    let e : OrthonormalBasis (Fin n) ℝ (Vec n) := EuclideanSpace.basisFun (Fin n) ℝ
    let D (f : Vec n → ℝ) (i : Fin n) (x : Vec n) := fderiv ℝ f x (e i)
    let Δ (f : Vec n → ℝ) (x : Vec n) :=
      ∑ i : Fin n, fderiv ℝ (fderiv ℝ f) x (e i) (e i)
    let w (x : Vec n) := χ x • U₀ x
    let P (i : Fin n) (x : Vec n) := χ x • A₀ i x
    let Q (i : Fin n) (x : Vec n) := (2 * D χ i x) • U₀ x
    let S (x : Vec n) := -(∑ i : Fin n, D χ i x • A₀ i x) - Δ χ x • U₀ x
    ∀ φ : Vec n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, Δ φ x • w x) =
        -(∑ i : Fin n, ∫ x, D φ i x • (P i x + Q i x)) + ∫ x, φ x • S x := by
  intro Ω U₀ A₀ hU₀ hA₀ χ hχ hχc hχΩ e D Δ w P Q S φ hφ hφc
  have hΩ : IsOpen Ω := Metric.isOpen_ball
  have hU₀zero : ∀ x ∉ Ω, U₀ x = 0 := by
    intro x hx
    exact Set.indicator_of_notMem hx U
  have hweak₀ : UnitBallWeakDivergence U₀ A := by
    dsimp only [UnitBallWeakDivergence] at hweak ⊢
    intro ψ hψ hψc hψΩ
    refine Eq.trans ?_ (hweak ψ hψ hψc hψΩ)
    apply setIntegral_congr_fun hΩ.measurableSet
    intro x hx
    have hxU : U₀ x = U x := Set.indicator_of_mem (show x ∈ Ω from hx) U
    change (∑ i : Fin n, fderiv ℝ (D ψ i) x (e i)) • U₀ x =
      (∑ i : Fin n, fderiv ℝ (D ψ i) x (e i)) • U x
    rw [hxU]
  have hglobal := weakDivergence_zeroExtension_global_tests hU₀zero hweak₀ hA₀
  have hcut : (∫ x, Δ φ x • w x) =
      -(∫ x, ∑ i : Fin n, D φ i x • (P i x + Q i x)) + ∫ x, φ x • S x :=
    weakDivergence_cutoff_columns_eq_divergence_add_source
      (u := U₀) (V := A₀) hΩ hU₀ hA₀ hglobal χ hχ hχc hχΩ φ hφ hφc

  have hDcont {f : Vec n → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin n) :
      Continuous (D f i) := by
    have hf₂ : ContDiff ℝ 2 f := hf.of_le (by decide)
    have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf₂.fderiv_right (by norm_num)
    exact (hd.clm_apply contDiff_const (g := fun _ : Vec n => e i)).continuous
  have hcol (i : Fin n) : Integrable (fun x => D φ i x • (P i x + Q i x)) := by
    have hP : Integrable (P i) :=
      (hA₀ i).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
        hχ.continuous hχc
    have hQsupp : HasCompactSupport (fun x => 2 * D χ i x) :=
      show HasCompactSupport ((fun _ : Vec n => (2 : ℝ)) * D χ i) from
        (hχc.fderiv_apply ℝ (e i)).mul_left
    have hQ : Integrable (Q i) :=
      hU₀.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
        (continuous_const.mul (hDcont hχ i)) hQsupp
    exact (hP.add hQ).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      (hDcont hφ i) (hφc.fderiv_apply ℝ (e i))
  have hsum : (∫ x, ∑ i : Fin n, D φ i x • (P i x + Q i x)) =
      ∑ i : Fin n, ∫ x, D φ i x • (P i x + Q i x) :=
    integral_finsetSum Finset.univ (fun i _ => hcol i)
  rw [hsum] at hcut
  exact hcut

end Schauder
