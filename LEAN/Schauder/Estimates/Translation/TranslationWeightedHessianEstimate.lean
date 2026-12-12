import Schauder.Estimates.Translation.TranslationLiftedGradientEstimate
import Schauder.PDE.Radial.Coordinates.FlatRadialForcingHolder
import Schauder.PDE.Radial.Coordinates.FlatRadialRayGradient
import Schauder.PDE.Radial.Coordinates.FlatRadialRayCoordinates
import Schauder.PDE.Radial.Coordinates.FlatRadialRayWeightedHessian
import Schauder.PDE.Interior.Poisson.WeakPoissonCoordinateSmul
import Schauder.PDE.Radial.Coordinates.RadialCoordinatePoissonSourceBounds
import Schauder.Analysis.Calculus.CoordinateProductHessian
import Schauder.PDE.Interior.Poisson.InteriorWeakPoissonSchauder

namespace Schauder

open MeasureTheory Set
open scoped BigOperators ContDiff NNReal ENNReal

private theorem radial_coordinate_product_source_bounds
    (k n d : ℕ) (A K α : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1)
    (i : Fin k) (V : Vec (k + n) → Vec d) (g : Point n → Vec d)
    (hg : cylHolder α 1 g ≤ (K : ℝ≥0∞))
    (hdec : ∀ p ∈ cylinder n 1, ‖g p‖ ≤ (K : ℝ) * p.1 ^ (α : ℝ))
    (hVA : ∀ x ∈ Metric.ball 0 (3 / 4 : ℝ), ‖fderiv ℝ V x‖ ≤ (A : ℝ))
    (hVα : HolderOnWith A α (fderiv ℝ V) (Metric.ball 0 (3 / 4 : ℝ))) :
    let L : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
    let O : Set (Vec (k + n)) := Metric.ball 0 (3 / 4)
    let Q (x : Vec (k + n)) := x (Fin.castAdd n i) •
      (‖(L x).1‖⁻¹ • g (‖(L x).1‖, (L x).2)) +
      (2 : ℝ) • fderiv ℝ V x (EuclideanSpace.basisFun (Fin (k + n)) ℝ (Fin.castAdd n i))
    HolderOnWith (2 * K + 2 * K + 2 * A) α Q O ∧
      ∀ x ∈ O, ‖Q x‖ ≤ ((K + 2 * A : ℝ≥0) : ℝ) := by
  intro L O Q
  let B : Set (Vec (k + n)) := Metric.ball 0 1
  have hOB : O ⊆ B := Metric.ball_subset_ball (by norm_num)
  let j := Fin.castAdd n i
  let r (x : Vec (k + n)) := ‖(L x).1‖
  let Y (x : Vec (k + n)) : Point n := (r x, (L x).2)
  let G (x : Vec (k + n)) := if (L x).1 = 0 then 0 else g (Y x)
  let E (a : Fin (k + n)) : Vec (k + n) := EuclideanSpace.basisFun (Fin (k + n)) ℝ a
  let ℓ : Vec k →L[ℝ] ℝ := EuclideanSpace.proj i
  let P : Vec (k + n) →L[ℝ] Vec k :=
    (ContinuousLinearMap.fst ℝ (Vec k) (Vec n)).comp L.toContinuousLinearMap
  have hP : ‖P‖ ≤ 1 :=
    P.opNorm_le_bound zero_le_one fun x => by
      rw [one_mul]
      change ‖(L x).1‖ ≤ ‖x‖
      exact (finAddEquivProd_norm_le k n x).1
  have hℓ : ‖ℓ‖ ≤ 1 :=
    ℓ.opNorm_le_bound zero_le_one fun x => by
      rw [one_mul]
      change ‖x i‖ ≤ ‖x‖
      exact PiLp.norm_apply_le x i
  have hPr (x : Vec (k + n)) (hx : x ∈ O) : ‖P x‖ ≤ 1 := by
    have hn : ‖x‖ < 1 := by
      simpa only [B, Metric.mem_ball, dist_zero_right] using hOB hx
    exact (finAddEquivProd_norm_le k n x).1.trans hn.le
  have hDsize (x : Vec (k + n)) (hx : x ∈ O) :
      ‖fderiv ℝ V x (E j)‖ ≤ (A : ℝ) := by
    have h := (fderiv ℝ V x).le_opNorm (E j)
    simpa only [E, OrthonormalBasis.norm_eq_one, mul_one] using h.trans
      (mul_le_mul_of_nonneg_right (hVA x hx) (norm_nonneg _))
  let eval := ContinuousLinearMap.apply ℝ (Vec d) (E j)
  have hEval : LipschitzWith 1 eval := by
    refine LipschitzWith.of_dist_le_mul fun P Q => ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
    simpa only [eval, ContinuousLinearMap.apply_apply, E, OrthonormalBasis.norm_eq_one, mul_one]
      using (P - Q).le_opNorm (E j)
  have hDholder : HolderOnWith A α (fun x => fderiv ℝ V x (E j)) O := by
    have hvα : HolderOnWith A α (fderiv ℝ V) O := hVα
    have h := hEval.holderWith.comp_holderOnWith hvα
    simp only [NNReal.coe_one, NNReal.rpow_one, one_mul] at h
    change HolderOnWith A α (fun x => fderiv ℝ V x (E j)) O at h
    exact h
  obtain ⟨hG, hGsize⟩ := holderOnWith_flatRadialForcing (k := k) hα hα₁ g hg hdec
  have hQeq (x : Vec (k + n)) :
      (ℓ (P x) / ‖P x‖) • G x + (2 : ℝ) • fderiv ℝ V x (E j) = Q x := by
    have hcoord : ℓ (P x) = x j := rfl
    change (ℓ (P x) / r x) • G x + (2 : ℝ) • fderiv ℝ V x (E j) = _
    rw [hcoord, div_eq_mul_inv, mul_smul]
    change x j • (r x)⁻¹ • G x + (2 : ℝ) • fderiv ℝ V x (E j) =
      x j • (r x)⁻¹ • g (Y x) + (2 : ℝ) • fderiv ℝ V x (E j)
    by_cases hx : (L x).1 = 0
    · simp [G, r, hx]
    · simp only [G, ite_eq_right hx]
  obtain ⟨hQα, hQM⟩ :=
    radialCoordinate_poissonSource_bounds P ℓ hP hℓ hα hα₁
      (hG.mono hOB) hDholder hPr (fun x hx => hGsize x (hOB hx)) hDsize
  let Q₀ (x : Vec (k + n)) := (ℓ (P x) / ‖P x‖) • G x +
    (2 : ℝ) • fderiv ℝ V x (E j)
  have hQQ : Q₀ = Q := funext hQeq
  have hQα' : HolderOnWith (2 * K + 2 * K + 2 * A) α Q O := by
    change HolderOnWith (2 * K + 2 * K + 2 * A) α Q₀ O at hQα
    exact hQQ ▸ hQα
  have hQM' (x : Vec (k + n)) (hx : x ∈ O) : ‖Q x‖ ≤ ((K + 2 * A : ℝ≥0) : ℝ) := by
    have h : ‖Q₀ x‖ ≤ (K : ℝ) + 2 * (A : ℝ) := hQM x hx
    rw [hQQ] at h
    simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat] using h
  exact ⟨hQα', hQM'⟩

/-- The corrected translation solution has both weighted estimates, with
a constant independent of the target dimension. -/
theorem exists_translation_remainder_weighted_hessian_estimate
    (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) (α : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ (m : ℕ) (hm : 1 ≤ m) (M K : ℝ≥0) (v g : Point n → Vec (k + m)),
      ContDiffOn ℝ 2 v (cylinder n 1) →
      (∀ p ∈ cylinder n 1, ‖v p‖ ≤ (M : ℝ)) →
      (∀ p ∈ cylinder n 1, translationOp k v p = p.1⁻¹ • g p) →
      cylHolder α 1 g ≤ (K : ℝ≥0∞) →
      (∀ y ∈ Metric.ball (0 : Vec n) 1, has_spine_value 1 g y 0) →
      (∀ p ∈ cylinder n 1, ‖g p‖ ≤ (K : ℝ) * p.1 ^ (α : ℝ)) →
      cylHolder α (1 / 2) (cylGradient v) + cylHolder α (1 / 2) (weightedHessian v) ≤
        ((C * (M + K) : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨Cg, Dg, hGrad⟩ := exists_translation_lifted_gradient_estimate k n hk hn α hα hα₁
  obtain ⟨Ch, hHess⟩ := interior_poisson_schauder_of_c1_ball_three_quarters (k + n) α hα hα₁
  let C₁ : ℝ≥0 := Cg * (1 + 2 * Dg)
  let C₂ : ℝ≥0 := Ch * (6 + 5 * C₁)
  let P₁ (A : ℝ≥0) : ℝ≥0 := (∑ _ : Fin (n + 1), A) + (∑ _ : Fin (n + 1), A)
  let P₂ (H : ℝ≥0) : ℝ≥0 :=
    (∑ _ : Fin (n + 1), ∑ _ : Fin (n + 1), H) +
      (∑ _ : Fin (n + 1), ∑ _ : Fin (n + 1), H)
  refine ⟨P₁ C₁ + P₂ (C₂ + 2 * C₁), ?_⟩
  intro m hm M K v g hv hM hEq hg hsp hdec
  let B : Set (Vec (k + n)) := Metric.ball 0 1
  let O : Set (Vec (k + n)) := Metric.ball 0 (3 / 4)
  let O' : Set (Vec (k + n)) := Metric.ball 0 (23 / 32)
  let i : Fin k := ⟨0, by omega⟩
  let j := Fin.castAdd n i
  let J : Point n →L[ℝ] Vec (k + n) := flatRadialRay i
  let L : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
  let r (x : Vec (k + n)) := ‖(L x).1‖
  let Y (x : Vec (k + n)) : Point n := (r x, (L x).2)
  let u := v ∘ Y
  let F (x : Vec (k + n)) := (r x)⁻¹ • g (Y x)
  let A := Cg * (M + Dg * K + Dg * K)
  let H := Ch * ((M + A) + (K + 2 * A) + (2 * K + 2 * K + 2 * A))
  let E (a : Fin (k + n)) : Vec (k + n) := EuclideanSpace.basisFun (Fin (k + n)) ℝ a
  obtain ⟨hPoisson, hF, V, hVu, hEqV, hV, hVM, hVA, hVα⟩ :=
    hGrad m hm M K v g hv hM hEq hg hsp hdec
  have hOB : O ⊆ B := Metric.ball_subset_ball (by norm_num)
  have huPoisson (φ : Vec (k + n) → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hφc : HasCompactSupport φ) (hφB : tsupport φ ⊆ B) :
      (∫ x in B, (∑ a : Fin (k + n), fderiv ℝ (fderiv ℝ φ) x
        (EuclideanSpace.single a 1) (EuclideanSpace.single a 1)) • u x) =
      ∫ x in B, φ x • F x := by
    have h := hPoisson φ hφ hφc hφB
    change (∫ x in B, (∑ a : Fin (k + n), fderiv ℝ (fderiv ℝ φ) x
        (EuclideanSpace.single a 1) (EuclideanSpace.single a 1)) • u x) =
      ∫ x in B, φ x • F x at h
    exact h
  have hVPoisson (φ : Vec (k + n) → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hφc : HasCompactSupport φ) (hφO : tsupport φ ⊆ O) :
      (∫ x in O, (∑ a : Fin (k + n), fderiv ℝ (fderiv ℝ φ) x
        (EuclideanSpace.single a 1) (EuclideanSpace.single a 1)) • V x) =
      ∫ x in O, φ x • F x := by
    exact weakPoisson_restrict_of_ae_eq (s := O) (t := B) (u := u) (v := V) (f := F)
      Metric.isOpen_ball.measurableSet hOB hVu huPoisson φ hφ hφc hφO
  let Q (x : Vec (k + n)) := x j • F x + (2 : ℝ) • fderiv ℝ V x (E j)
  let W (x : Vec (k + n)) := x j • V x
  obtain ⟨hQα', hQM'⟩ :=
    radial_coordinate_product_source_bounds k n (k + m) A K α hα hα₁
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
    hHess (k + m) W Q (M + A) (K + 2 * A) (2 * K + 2 * K + 2 * A)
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
  let Bdata := M + K
  have hMB : M ≤ Bdata := le_add_of_nonneg_right zero_le
  have hKB : K ≤ Bdata := le_add_of_nonneg_left zero_le
  have hAB : A ≤ C₁ * Bdata := by
    calc
      A ≤ Cg * (Bdata + Dg * Bdata + Dg * Bdata) := by
        unfold A
        gcongr
      _ = _ := by unfold C₁; ring
  have hHB : H ≤ C₂ * Bdata := by
    calc
      H ≤ Ch * ((Bdata + C₁ * Bdata) + (Bdata + 2 * (C₁ * Bdata)) +
          (2 * Bdata + 2 * Bdata + 2 * (C₁ * Bdata))) := by
        unfold H
        gcongr
      _ = _ := by unfold C₂; ring
  have hEnd : P₁ A + P₂ (H + 2 * A) ≤ (P₁ C₁ + P₂ (C₂ + 2 * C₁)) * Bdata := by
    calc
      _ ≤ P₁ (C₁ * Bdata) + P₂ (C₂ * Bdata + 2 * (C₁ * Bdata)) := by
        unfold P₁ P₂
        gcongr
      _ = _ := by
        simp only [P₁, P₂, Finset.sum_const]
        simp only [nsmul_eq_mul]
        ring
  have hEst := add_le_add hGradResult hHessResult
  rw [← ENNReal.coe_add] at hEst
  exact hEst.trans (by exact_mod_cast hEnd)

end Schauder
