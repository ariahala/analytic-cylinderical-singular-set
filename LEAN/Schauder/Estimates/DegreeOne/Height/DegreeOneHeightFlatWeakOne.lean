import Schauder.Estimates.DegreeOne.Reduction.DegreeOneFlatChart
import Schauder.Estimates.DegreeOne.Reduction.DegreeOneFlatChartLaplacian
import Schauder.Estimates.DegreeOne.Height.DegreeOneHeightWeakOne

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology RealInnerProductSpace

theorem degree_one_height_weak_one_on_flat_ball :
∀ {n d : ℕ} {z f : Point n → Vec d}, degree_one_weak 1 z f →
    let L : Vec (1 + n) ≃L[ℝ] Vec 1 × Vec n := EuclideanSpace.finAddEquivProd
    let P : Vec 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
    let A : Vec (1 + n) ≃L[ℝ] Point n :=
      L.trans (P.prodCongr (ContinuousLinearEquiv.refl ℝ (Vec n)))
    let D : Set (Point n) := doubledUnit n
    let B : Set (Vec (1 + n)) := Metric.ball 0 1
    let W (p : Point n) : Vec d := p.1 • z (|p.1|, p.2)
    let F (p : Point n) : Vec d := p.1⁻¹ • f (|p.1|, p.2)
    ∀ (φ : Vec (1 + n) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
      ∀ J : Vec d →L[ℝ] ℝ,
      IntegrableOn (fun p => J (W p) * translationOp 1 (φ ∘ A.symm) p) D →
      IntegrableOn (fun p => J (F p) * (φ ∘ A.symm) p) D →
      (∫ X in B, J (W (A X)) * (∑ i : Fin (1 + n), fderiv ℝ (fderiv ℝ φ) X
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1))) =
      ∫ X in B, J (F (A X)) * φ X := by
  intro n d z f hw L P A D B W F φ hφ hφcompact hφsubset J hG hH
  obtain ⟨hAvol, _, _, hAB, _, _⟩ := degree_one_flatChart_properties n
  change MeasurePreserving A at hAvol
  change MapsTo A B D at hAB
  have hAemb : MeasurableEmbedding A := A.toHomeomorph.measurableEmbedding

  let ψ : Point n → ℝ := φ ∘ A.symm
  have hψsmooth : ContDiff ℝ ∞ ψ :=
    hφ.comp A.symm.toContinuousLinearMap.contDiff
  have hψsupp : tsupport ψ = A '' tsupport φ := by
    calc
      tsupport ψ = A.symm ⁻¹' tsupport φ := by
        change tsupport (φ ∘ A.symm.toHomeomorph) =
          A.symm.toHomeomorph ⁻¹' tsupport φ
        apply tsupport_comp_eq_preimage <;>
          first | exact A.symm.toHomeomorph.isOpenMap | exact A.symm.continuous
      _ = A '' tsupport φ := by
        ext p
        constructor
        · intro hp
          exact ⟨A.symm p, hp, A.apply_symm_apply p⟩
        · rintro ⟨X, hX, rfl⟩
          change A.symm (A X) ∈ tsupport φ
          rwa [A.symm_apply_apply]
  have hψcompact : HasCompactSupport ψ := by
    change IsCompact (tsupport ψ)
    rw [hψsupp]
    exact (show IsCompact (tsupport φ) from hφcompact).image A.continuous
  have hψsubset : tsupport ψ ⊆ D := by
    rw [hψsupp]
    rintro p ⟨X, hX, rfl⟩
    exact hAB (hφsubset hX)
  let Ψ : TestFunction (doubledUnit n) ℝ ⊤ := by
    refine ⟨ψ, ?_, ?_, ?_⟩
    all_goals first | exact hψsmooth | exact hψcompact | exact hψsubset

  let G (p : Point n) : ℝ := J (W p) * translationOp 1 ψ p
  let H (p : Point n) : ℝ := J (F p) * ψ p
  have hweak : (∫ p in D, G p) = ∫ p in D, H p :=
    degree_one_height_weak_one_on_doubled_cylinder hw Ψ J hG hH

  let C : Set (Vec (1 + n)) := A ⁻¹' D
  have hBC : B ⊆ C := hAB
  have hCm : MeasurableSet C :=
    (doubledUnit n).isOpen.measurableSet.preimage A.continuous.measurable
  let U (X : Vec (1 + n)) : ℝ :=
    J (W (A X)) * (∑ i : Fin (1 + n), fderiv ℝ (fderiv ℝ φ) X
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
  let V (X : Vec (1 + n)) : ℝ := J (F (A X)) * φ X
  have hU (X : Vec (1 + n)) : U X = G (A X) := by
    have hLap :
        (∑ i : Fin (1 + n), fderiv ℝ (fderiv ℝ φ) X
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) =
          translationOp 1 ψ (A X) :=
      degree_one_flatChart_laplacian φ hφ X
    exact congrArg (fun a : ℝ => J (W (A X)) * a) hLap
  have hV (X : Vec (1 + n)) : V X = H (A X) := by
    change J (F (A X)) * φ X = J (F (A X)) * φ (A.symm (A X))
    rw [A.symm_apply_apply]

  have hrestrict (g : Vec (1 + n) → ℝ) (hg : ∀ X ∈ C \ B, g X = 0) :
      (∫ X in B, g X) = ∫ X in C, g X := by
    have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
    first
    | apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero <;> assumption
    | symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero <;> assumption
  have hnotSupport (X : Vec (1 + n)) (hX : X ∉ B) : X ∉ tsupport φ :=
    fun h => hX (hφsubset h)
  have hUzero (X : Vec (1 + n)) (hX : X ∈ C \ B) : U X = 0 := by
    have hX' : X ∉ tsupport (fderiv ℝ φ) :=
      fun h => hnotSupport X hX.2 (tsupport_fderiv_subset ℝ h)
    have h₂ : fderiv ℝ (fderiv ℝ φ) X = 0 := by
      apply fderiv_of_notMem_tsupport
      exact hX'
    change J (W (A X)) * (∑ i : Fin (1 + n), fderiv ℝ (fderiv ℝ φ) X
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) = 0
    rw [h₂]
    simp only [ContinuousLinearMap.zero_apply, Finset.sum_const_zero, mul_zero]
  have hVzero (X : Vec (1 + n)) (hX : X ∈ C \ B) : V X = 0 := by
    have hzero : φ X = 0 := by
      by_contra hne
      exact hnotSupport X hX.2 (subset_closure (show X ∈ Function.support φ from hne))
    change J (F (A X)) * φ X = 0
    rw [hzero, mul_zero]

  change (∫ X in B, U X) = ∫ X in B, V X
  calc
    (∫ X in B, U X) = ∫ X in C, U X := hrestrict U hUzero
    _ = ∫ X in C, G (A X) := setIntegral_congr_fun hCm (fun X _ => hU X)
    _ = ∫ p in D, G p := hAvol.setIntegral_preimage_emb hAemb (s := D) (g := G)
    _ = ∫ p in D, H p := hweak
    _ = ∫ X in C, H (A X) :=
      (hAvol.setIntegral_preimage_emb hAemb (s := D) (g := H)).symm
    _ = ∫ X in C, V X := setIntegral_congr_fun hCm (fun X _ => (hV X).symm)
    _ = ∫ X in B, V X := (hrestrict V hVzero).symm

end Schauder
