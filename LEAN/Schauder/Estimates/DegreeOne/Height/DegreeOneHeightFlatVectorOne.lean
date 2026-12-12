import Schauder.Estimates.DegreeOne.Height.DegreeOneHeightFlatWeakOne
import Schauder.Estimates.DegreeOne.Reduction.DegreeOneFlatChartLaplacian
import Schauder.Estimates.DegreeOne.Reduction.DegreeOneFlatChart
import Schauder.PDE.Radial.Lifting.FlatRadialLiftLaplacian

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology RealInnerProductSpace

set_option maxHeartbeats 400000 in
theorem degree_one_height_vector_weak_one_on_flat_ball :
∀ {n d : ℕ} {z f : Point n → Vec d}, degree_one_weak 1 z f →
    let L : Vec (1 + n) ≃L[ℝ] Vec 1 × Vec n := EuclideanSpace.finAddEquivProd
    let P : Vec 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
    let A : Vec (1 + n) ≃L[ℝ] Point n :=
      L.trans (P.prodCongr (ContinuousLinearEquiv.refl ℝ (Vec n)))
    let D : Set (Point n) := doubledUnit n
    let B : Set (Vec (1 + n)) := Metric.ball 0 1
    let W (p : Point n) : Vec d := p.1 • z (|p.1|, p.2)
    let F (p : Point n) : Vec d := p.1⁻¹ • f (|p.1|, p.2)
    IntegrableOn W D → IntegrableOn F D →
    ∀ (φ : Vec (1 + n) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
      (∫ X in B, (∑ i : Fin (1 + n), fderiv ℝ (fderiv ℝ φ) X
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) • W (A X)) =
      ∫ X in B, φ X • F (A X) := by
  intro n d z f hw L P A D B W F hW hF φ hφ hcompact hsupport
  let ψ : Point n → ℝ := φ ∘ A.symm
  have hψ : ContDiff ℝ ∞ ψ :=
    hφ.comp A.symm.toContinuousLinearMap.contDiff
  have hψ₂ : ContDiff ℝ 2 ψ :=
    hψ.of_le (by first | decide | exact le_top | simp)
  have hsecond : Continuous (fderiv ℝ (fderiv ℝ ψ)) :=
    ((hψ₂.fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuous
  have hEval (v : Point n) :
      Continuous (fun p => fderiv ℝ (fderiv ℝ ψ) p v v) :=
    (hsecond.clm_apply continuous_const).clm_apply continuous_const
  have hOpEq : translationOp 1 ψ = fun p =>
      fderiv ℝ (fderiv ℝ ψ) p (radialDir n) (radialDir n) +
        ∑ i : Fin n, fderiv ℝ (fderiv ℝ ψ) p (tangentDir i) (tangentDir i) := by
    funext p
    have hp : ContDiffAt ℝ 2 ψ p := hψ₂.contDiffAt
    simp only [translationOp, Nat.cast_one, sub_self, zero_div, zero_smul, add_zero,
      dirDeriv_dirDeriv_eq_secondFDeriv hp]
  have hOp : Continuous (translationOp 1 ψ) := by
    rw [hOpEq]
    exact (hEval (radialDir n)).add
      (continuous_finsetSum _ (fun i _ => hEval (tangentDir i)))

  let K : Set (Point n) := Set.Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall 0 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hDK : D ⊆ K := by
    intro p hp
    change p ∈ Set.Ioo (-1 : ℝ) 1 ×ˢ Metric.ball 0 1 at hp
    exact ⟨⟨hp.1.1.le, hp.1.2.le⟩,
      Metric.mem_closedBall.mpr (Metric.mem_ball.mp hp.2).le⟩
  have hDm : MeasurableSet D := (doubledUnit n).isOpen.measurableSet
  have hTest (g : Point n → ℝ) (hg : Continuous g)
      (u : Point n → Vec d) (hu : IntegrableOn u D) :
      IntegrableOn (fun p => g p • u p) D := by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
    have hbound : ∀ᵐ p ∂volume.restrict D, ‖g p‖ ≤ M := by
      filter_upwards [ae_restrict_mem hDm] with p hp
      exact hM p (hDK hp)
    exact hu.bdd_smul M hg.aestronglyMeasurable hbound
  let G (p : Point n) : Vec d := translationOp 1 ψ p • W p
  let H (p : Point n) : Vec d := ψ p • F p
  have hG : IntegrableOn G D := hTest (translationOp 1 ψ) hOp W hW
  have hH : IntegrableOn H D := hTest ψ hψ.continuous F hF

  obtain ⟨hAvol, _, _, hAB, _, _⟩ := degree_one_flatChart_properties n
  change MeasurePreserving A at hAvol
  change MapsTo A B D at hAB
  have hAemb : MeasurableEmbedding A := A.toHomeomorph.measurableEmbedding
  have hPull (g : Point n → Vec d) (hg : IntegrableOn g D) :
      IntegrableOn (fun X => g (A X)) B := by
    have hAC : MeasurePreserving A (volume.restrict (A ⁻¹' D)) (volume.restrict D) :=
      hAvol.restrict_preimage hDm
    have hgC : IntegrableOn (fun X => g (A X)) (A ⁻¹' D) := by
      change Integrable (g ∘ A) (volume.restrict (A ⁻¹' D))
      first
      | exact (hAC.integrable_comp_emb hAemb).2 hg
      | exact hAC.integrable_comp_of_integrable hg
    exact hgC.mono_set hAB

  let Δ (X : Vec (1 + n)) : ℝ :=
    ∑ i : Fin (1 + n), fderiv ℝ (fderiv ℝ φ) X
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
  let U (X : Vec (1 + n)) : Vec d := Δ X • W (A X)
  let V (X : Vec (1 + n)) : Vec d := φ X • F (A X)
  have hUeq : U = fun X => G (A X) := by
    funext X
    have hLap : Δ X = translationOp 1 ψ (A X) :=
      degree_one_flatChart_laplacian φ hφ X
    exact congrArg (fun a : ℝ => a • W (A X)) hLap
  have hVeq : V = fun X => H (A X) := by
    funext X
    change φ X • F (A X) = φ (A.symm (A X)) • F (A X)
    rw [A.symm_apply_apply]
  have hU : IntegrableOn U B := hUeq ▸ hPull G hG
  have hV : IntegrableOn V B := hVeq ▸ hPull H hH

  change (∫ X in B, U X) = ∫ X in B, V X
  ext i
  let J : Vec d →L[ℝ] ℝ := EuclideanSpace.proj i
  change J (∫ X in B, U X) = J (∫ X in B, V X)
  have hJsmul (a : ℝ) (v : Vec d) : J (a • v) = J v * a := by
    rw [map_smul, smul_eq_mul, mul_comm]
  have hGJ : IntegrableOn (fun p => J (W p) * translationOp 1 ψ p) D := by
    change Integrable (fun p => J (W p) * translationOp 1 ψ p) (volume.restrict D)
    simpa only [Function.comp_apply, G, hJsmul] using (J.integrable_comp hG)
  have hHJ : IntegrableOn (fun p => J (F p) * ψ p) D := by
    change Integrable (fun p => J (F p) * ψ p) (volume.restrict D)
    simpa only [Function.comp_apply, H, hJsmul] using (J.integrable_comp hH)
  have hweak :
      (∫ X in B, J (W (A X)) * Δ X) = ∫ X in B, J (F (A X)) * φ X :=
    degree_one_height_weak_one_on_flat_ball hw φ hφ hcompact hsupport J hGJ hHJ
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  calc
    J (∫ X in B, U X) = ∫ X in B, J (U X) := by
      first
      | exact (J.integral_comp_comm hU).symm
      | exact J.integral_comp_comm hU
    _ = ∫ X in B, J (W (A X)) * Δ X :=
      setIntegral_congr_fun hBm (fun X _ => hJsmul (Δ X) (W (A X)))
    _ = ∫ X in B, J (F (A X)) * φ X := hweak
    _ = ∫ X in B, J (V X) :=
      setIntegral_congr_fun hBm (fun X _ => (hJsmul (φ X) (F (A X))).symm)
    _ = J (∫ X in B, V X) := by
      first
      | exact J.integral_comp_comm hV
      | exact (J.integral_comp_comm hV).symm

end Schauder
