import Schauder.PDE.Radial.Cutoff.LogCutoffTest
import Schauder.PDE.Radial.Coordinates.OffAxisPoissonTest
import Schauder.Analysis.Calculus.CutoffLaplacianProduct
import Schauder.PDE.Radial.Coordinates.FlatCartesianChart

namespace Schauder

open Filter MeasureTheory
open scoped BigOperators ContDiff Topology

/-- The finite-cutoff test identity in `manuscript.tex:3033–3042`, before
separating the main term from the commutators. -/
theorem integral_expanded_radialLogCutoff_test_eq
    {k n q : ℕ} (_hk : 2 ≤ k) (L : ℝ) (hL : 0 < L)
    {u F : Vec (k + n) → Vec q} {φ : Vec (k + n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφB : tsupport φ ⊆ Metric.ball (0 : Vec (k + n)) 1) :
    let B : Set (Vec (k + n)) := Metric.ball 0 1
    let x : Vec (k + n) →L[ℝ] Vec k :=
      (ContinuousLinearMap.fst ℝ (Vec k) (Vec n)).comp
        (EuclideanSpace.finAddEquivProd :
          Vec (k + n) ≃L[ℝ] Vec k × Vec n).toContinuousLinearMap
    let S : Set (Vec (k + n)) := {X | x X = 0}
    let η : Vec (k + n) → ℝ := fun X => radialLogCutoff L ‖x X‖
    let e (i : Fin (k + n)) : Vec (k + n) := EuclideanSpace.single i 1
    let Δ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
        (w : Vec (k + n) → V) (X : Vec (k + n)) :=
      ∑ i : Fin (k + n), fderiv ℝ (fderiv ℝ w) X (e i) (e i)
    ContDiffOn ℝ 2 u (B \ S) →
      (∀ X ∈ B \ S, Δ u X = F X) →
      (∫ X in B, (η X * Δ (V := ℝ) φ X +
        2 * (∑ i : Fin (k + n), fderiv ℝ η X (e i) * fderiv ℝ φ X (e i)) +
        φ X * Δ (V := ℝ) η X) • u X) =
        ∫ X in B, (η X * φ X) • F X := by
  intro B x S η e Δ hu hF
  let Ω := B \ S
  let ψ : Vec (k + n) → ℝ := fun X => η X * φ X
  have htest : ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ω :=
    radialLogCutoff_mul_test x L hL hφ hφc hφB
  obtain ⟨hψ, hψc, hψΩ⟩ := htest
  have hS : IsClosed S := isClosed_eq x.continuous continuous_const
  have hΩ : IsOpen Ω := Metric.isOpen_ball.inter hS.isOpen_compl
  have hibp : (∫ X in Ω, Δ ψ X • u X) = ∫ X in Ω, ψ X • Δ u X :=
    integral_laplacian_test_eq_offAxis hΩ hu hψ hψc hψΩ

  have hη : ContDiff ℝ ∞ η := (contDiff_radialLogCutoff_norm k L hL).comp x.contDiff
  have htwo : (2 : WithTop ℕ∞) ≤ ∞ := by
    first
    | exact le_top
    | exact_mod_cast (le_top : (2 : ℕ∞) ≤ ⊤)
    | norm_num
  have he (i : Fin (k + n)) :
      EuclideanSpace.single i (1 : ℝ) = EuclideanSpace.basisFun (Fin (k + n)) ℝ i := by
    symm
    first
    | rfl
    | exact EuclideanSpace.basisFun_apply i
    | simp [EuclideanSpace.basisFun, EuclideanSpace.single] <;> rfl
  have hprod (X : Vec (k + n)) :
      Δ (V := ℝ) ψ X = η X * Δ (V := ℝ) φ X +
        2 * (∑ i : Fin (k + n), fderiv ℝ η X (e i) * fderiv ℝ φ X (e i)) +
        φ X * Δ (V := ℝ) η X := by
    simpa only [ψ, Δ, e, he] using
      sum_secondFDeriv_mul_apply_eq_cutoff η φ (hη.of_le htwo) (hφ.of_le htwo) X

  -- Both the test and its second derivatives vanish off its topological support.
  have hoff {X : Vec (k + n)} (hX : X ∉ tsupport ψ) :
      ∀ᶠ Y in 𝓝 X, Y ∉ tsupport ψ :=
    isClosed_closure.isOpen_compl.mem_nhds hX
  have hψzero {X : Vec (k + n)} (hX : X ∉ tsupport ψ) :
      ψ =ᶠ[𝓝 X] fun _ => 0 := by
    filter_upwards [hoff hX] with Y hY
    by_contra h
    exact hY (subset_closure (show Y ∈ Function.support ψ from h))
  have hΔzero {X : Vec (k + n)} (hX : X ∉ tsupport ψ) : Δ ψ X = 0 := by
    have hd : fderiv ℝ ψ =ᶠ[𝓝 X] fun _ => 0 := by
      filter_upwards [hoff hX] with Y hY
      simpa using (hψzero hY).fderiv_eq (𝕜 := ℝ)
    have hdd : fderiv ℝ (fderiv ℝ ψ) X = 0 := by
      simpa using hd.fderiv_eq (𝕜 := ℝ)
    simp [Δ, hdd]
  have hrestrict (g : Vec (k + n) → Vec q) (hg : ∀ X ∉ Ω, g X = 0) :
      (∫ X in B, g X) = ∫ X in Ω, g X := by
    calc
      (∫ X in B, g X) = ∫ X, g X :=
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun X hX => hg X (fun h => hX h.1))
      _ = ∫ X in Ω, g X :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hg).symm
  have hleft : (∫ X in B, Δ ψ X • u X) = ∫ X in Ω, Δ ψ X • u X := by
    apply hrestrict
    intro X hX
    rw [hΔzero (fun h => hX (hψΩ h)), zero_smul]
  have hright : (∫ X in B, ψ X • F X) = ∫ X in Ω, ψ X • F X := by
    apply hrestrict
    intro X hX
    rw [(hψzero (fun h => hX (hψΩ h))).eq_of_nhds, zero_smul]
  calc
    _ = (∫ X in B, Δ ψ X • u X) :=
      integral_congr_ae (Eventually.of_forall fun X =>
        congrArg (fun a : ℝ => a • u X) (hprod X).symm)
    _ = (∫ X in Ω, Δ ψ X • u X) := hleft
    _ = (∫ X in Ω, ψ X • Δ u X) := hibp
    _ = (∫ X in Ω, ψ X • F X) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with X hX
      rw [hF X hX]
    _ = _ := hright.symm

end Schauder
