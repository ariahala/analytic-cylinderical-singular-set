import Schauder.Estimates.Translation.TranslationWeightedHessianEstimate

namespace Schauder

open MeasureTheory Set
open scoped BigOperators ContDiff NNReal ENNReal

open private radial_coordinate_product_source_bounds from
  Schauder.Estimates.Translation.TranslationWeightedHessianEstimate

/-- The coordinate-product estimate applies to any radial lift with the stated
flat weak equation and Hölder gradient, including effective dimension one. -/
theorem exists_translation_weighted_hessian_of_lifted_gradient
    (k n : ℕ) (hk : 0 < k) (α : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ (d : ℕ) (M K A : ℝ≥0) (v g : Point n → Vec d),
      ContDiffOn ℝ 2 v (cylinder n 1) →
      cylHolder α 1 g ≤ (K : ℝ≥0∞) →
      (∀ p ∈ cylinder n 1, ‖g p‖ ≤ (K : ℝ) * p.1 ^ (α : ℝ)) →
      let L : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
      let B : Set (Vec (k + n)) := Metric.ball 0 1
      let O : Set (Vec (k + n)) := Metric.ball 0 (3 / 4)
      let u (x : Vec (k + n)) := v (‖(L x).1‖, (L x).2)
      let F (x : Vec (k + n)) := ‖(L x).1‖⁻¹ • g (‖(L x).1‖, (L x).2)
      (∀ φ : Vec (k + n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
        (∫ x in B, (∑ i : Fin (k + n), fderiv ℝ (fderiv ℝ φ) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) • u x) =
        ∫ x in B, φ x • F x) →
      IntegrableOn F B →
      ∀ V : Vec (k + n) → Vec d,
        V =ᵐ[volume.restrict O] u →
        EqOn V u (O \ {x | (L x).1 = 0}) →
        ContDiffOn ℝ 1 V O →
        (∀ x ∈ O, ‖V x‖ ≤ (M : ℝ)) →
        (∀ x ∈ O, ‖fderiv ℝ V x‖ ≤ (A : ℝ)) →
        HolderOnWith A α (fderiv ℝ V) O →
        cylHolder α (1 / 2) (cylGradient v) + cylHolder α (1 / 2) (weightedHessian v) ≤
          ((C * (M + K + A) : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨Ch, hHess⟩ := interior_poisson_schauder_of_c1_ball_three_quarters (k + n) α hα hα₁
  let C₂ : ℝ≥0 := 11 * Ch
  let P₁ (A : ℝ≥0) : ℝ≥0 := (∑ _ : Fin (n + 1), A) + (∑ _ : Fin (n + 1), A)
  let P₂ (H : ℝ≥0) : ℝ≥0 :=
    (∑ _ : Fin (n + 1), ∑ _ : Fin (n + 1), H) +
      (∑ _ : Fin (n + 1), ∑ _ : Fin (n + 1), H)
  refine ⟨P₁ 1 + P₂ (C₂ + 2), ?_⟩
  intro d M K A v g hv hg hdec L B O u F hPoisson hF V hVu hEqV hV hVM hVA hVα
  let O' : Set (Vec (k + n)) := Metric.ball 0 (23 / 32)
  let i : Fin k := ⟨0, hk⟩
  let j := Fin.castAdd n i
  let J : Point n →L[ℝ] Vec (k + n) := flatRadialRay i
  let r (x : Vec (k + n)) := ‖(L x).1‖
  let Y (x : Vec (k + n)) : Point n := (r x, (L x).2)
  let H := Ch * ((M + A) + (K + 2 * A) + (2 * K + 2 * K + 2 * A))
  let E (a : Fin (k + n)) : Vec (k + n) := EuclideanSpace.basisFun (Fin (k + n)) ℝ a
  have hOB : O ⊆ B := Metric.ball_subset_ball (by norm_num)
  have hVPoisson (φ : Vec (k + n) → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hφc : HasCompactSupport φ) (hφO : tsupport φ ⊆ O) :
      (∫ x in O, (∑ a : Fin (k + n), fderiv ℝ (fderiv ℝ φ) x
        (EuclideanSpace.single a 1) (EuclideanSpace.single a 1)) • V x) =
      ∫ x in O, φ x • F x := by
    exact weakPoisson_restrict_of_ae_eq (s := O) (t := B) (u := u) (v := V) (f := F)
      Metric.isOpen_ball.measurableSet hOB hVu hPoisson φ hφ hφc hφO
  let Q (x : Vec (k + n)) := x j • F x + (2 : ℝ) • fderiv ℝ V x (E j)
  let W (x : Vec (k + n)) := x j • V x
  obtain ⟨hQα', hQM'⟩ :=
    radial_coordinate_product_source_bounds k n d A K α hα hα₁
      i V g hg hdec hVA hVα
  have hW : ContDiffOn ℝ 1 W O := ((EuclideanSpace.proj j).contDiff.contDiffOn).smul hV
  have hWA (x : Vec (k + n)) (hx : x ∈ O) : ‖fderiv ℝ W x‖ ≤ ((M + A : ℝ≥0) : ℝ) := by
    simpa only [W, NNReal.coe_add] using
      norm_fderiv_coordinate_smul_le_of_mem_ball_three_quarters j hx
        ((hV.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by decide))
        (hVM x hx) (hVA x hx)
  have hWP := weakPoisson_coordinate_smul_on_open j Metric.isOpen_ball hV
    ((hF.mono_set hOB).locallyIntegrableOn) (by
      intro φ hφ hφc hφO
      simpa only [E, EuclideanSpace.basisFun_apply] using hVPoisson φ hφ hφc hφO)
  have hWweak (φ : Vec (k + n) → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hφc : HasCompactSupport φ) (hφO : tsupport φ ⊆ O) :
      (∫ x in O, (∑ a : Fin (k + n), fderiv ℝ (fun z => fderiv ℝ φ z (E a)) x (E a)) • W x) =
      ∫ x in O, φ x • Q x := by
    have hφ₂ (x : Vec (k + n)) (a : Fin (k + n)) :
        fderiv ℝ (fun z => fderiv ℝ φ z (E a)) x (E a) =
          fderiv ℝ (fderiv ℝ φ) x (E a) (E a) := by
      let eval := ContinuousLinearMap.apply ℝ ℝ (E a)
      have hd := ((hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
      have hf : fderiv ℝ (fun z => fderiv ℝ φ z (E a)) x =
          eval.comp (fderiv ℝ (fderiv ℝ φ) x) := (eval.hasFDerivAt.comp x hd).fderiv
      simp only [hf, ContinuousLinearMap.comp_apply, eval, ContinuousLinearMap.apply_apply]
    simp_rw [hφ₂]
    simpa only [W, Q, E] using hWP φ hφ hφc hφO
  obtain ⟨hW₂, hWsize, hWα⟩ :=
    hHess d W Q (M + A) (K + 2 * A) (2 * K + 2 * K + 2 * A)
      hW hWA hQM' hQα' hWweak
  have hJ' : MapsTo J (cylinder n (1 / 2)) O' := fun _ hp => flatRadialRay_halfCylinder_mem_ball i hp
  have hJ : MapsTo J (cylinder n (1 / 2)) O := fun p hp =>
    Metric.ball_subset_ball (by norm_num : (23 / 32 : ℝ) ≤ 3 / 4) (hJ' hp)
  have hVray : EqOn v (V ∘ J) (cylinder n (1 / 2)) := by
    intro p hp
    have ht : Y (J p) = p := flatRadialRay_to_cylinder i p hp.1.1.le
    have hnon : (L (J p)).1 ≠ 0 := by
      intro h
      have hp₀ := congrArg Prod.fst ht
      simp only [Y, r, h, norm_zero] at hp₀
      exact hp.1.1.ne' hp₀.symm
    have he := hEqV (show J p ∈ O \ {x | (L x).1 = 0} from ⟨hJ hp, hnon⟩)
    change V (J p) = v (Y (J p)) at he
    rw [ht] at he
    exact he.symm
  have hWray : EqOn (fun p : Point n => p.1 • v p) (W ∘ J) (cylinder n (1 / 2)) := by
    intro p hp
    change p.1 • v p = J p j • V (J p)
    rw [flatRadialRay_coordinate i p]
    exact congrArg (fun z => p.1 • z) (hVray hp)
  have hGradResult := cylHolder_cylGradient_le_of_flatRadialRay i α A v V hV hVA hVα hVray
  have hHessResult := cylHolder_weightedHessian_le_of_flatRadialRay i α A H v V W
    Metric.isOpen_ball Metric.isOpen_ball hJ hJ'
    (hv.mono (Set.prod_mono (Set.Ioo_subset_Ioo le_rfl (by norm_num))
      (Metric.ball_subset_ball (by norm_num)))) hV hW₂ hVA hWsize hVα hWα hVray hWray
  let Bdata := M + K + A
  have hMB : M ≤ Bdata :=
    (le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le)
  have hKB : K ≤ Bdata :=
    (le_add_of_nonneg_left zero_le).trans (le_add_of_nonneg_right zero_le)
  have hAB : A ≤ Bdata := le_add_of_nonneg_left zero_le
  have hHB : H ≤ C₂ * Bdata := by
    calc
      H ≤ Ch * ((Bdata + Bdata) + (Bdata + 2 * Bdata) +
          (2 * Bdata + 2 * Bdata + 2 * Bdata)) := by
        unfold H
        gcongr
      _ = _ := by unfold C₂; ring
  have hEnd : P₁ A + P₂ (H + 2 * A) ≤ (P₁ 1 + P₂ (C₂ + 2)) * Bdata := by
    calc
      _ ≤ P₁ Bdata + P₂ (C₂ * Bdata + 2 * Bdata) := by
        unfold P₁ P₂
        gcongr
      _ = _ := by
        simp only [P₁, P₂, Finset.sum_const, nsmul_eq_mul]
        ring
  have hEst := add_le_add hGradResult hHessResult
  rw [← ENNReal.coe_add] at hEst
  exact hEst.trans (by exact_mod_cast hEnd)

end Schauder
