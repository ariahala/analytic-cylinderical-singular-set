import Schauder.Analysis.Calculus.CutoffLaplacianProduct
import Schauder.Analysis.Calculus.LineIBPOnSupport

namespace Schauder

open ContinuousLinearMap Function MeasureTheory Set
open scoped BigOperators ContDiff

private theorem fderiv_apply_continuousOn_of_contDiffOn_one
    {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (Vec d)} (hU : IsOpen U) {v : Vec d → F}
    (hv : ContDiffOn ℝ 1 v U) (a : Vec d) :
    ContinuousOn (fun x => fderiv ℝ v x a) U := by
  have h : ContDiffOn ℝ 0 (fderiv ℝ v) U :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen hU).mp
      (show ContDiffOn ℝ (0 + 1) v U from hv)).2.2
  exact h.continuousOn.clm_apply continuousOn_const

/-- The source after multiplying a weak Poisson solution by a coordinate remains
locally integrable. -/
theorem weakPoisson_coordinate_smul_source_locallyIntegrableOn
    {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) {U : Set (Vec d)} (hU : IsOpen U) {v h : Vec d → F}
    (hv : ContDiffOn ℝ 1 v U) (hh : LocallyIntegrableOn h U volume) :
    LocallyIntegrableOn
      (fun x => x i • h x + (2 : ℝ) • fderiv ℝ v x (EuclideanSpace.basisFun (Fin d) ℝ i))
      U volume := by
  apply (locallyIntegrableOn_iff hU.isLocallyClosed).mpr
  intro K hKU hK
  let L : Vec d →L[ℝ] ℝ := EuclideanSpace.proj i
  let a := EuclideanSpace.basisFun (Fin d) ℝ i
  have h₁ := (hh.integrableOn_compact_subset hKU hK).continuousOn_smul
    L.continuous.continuousOn hK
  have h₂ : IntegrableOn (fun x => fderiv ℝ v x a) K volume :=
    ((fderiv_apply_continuousOn_of_contDiffOn_one hU hv a).mono hKU).integrableOn_compact hK
  exact h₁.add (h₂.smul (2 : ℝ))

/-- Multiplying a weak Poisson solution by a coordinate adds twice the corresponding
first derivative to the coordinate multiple of its source. -/
theorem weakPoisson_coordinate_smul_on_open
    {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (i : Fin d) {U : Set (Vec d)} (hU : IsOpen U) {v h : Vec d → F}
    (hv : ContDiffOn ℝ 1 v U) (hh : LocallyIntegrableOn h U volume)
    (hweak : ∀ φ : Vec d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      let e := EuclideanSpace.basisFun (Fin d) ℝ
      (∫ x in U, (∑ j : Fin d, fderiv ℝ (fderiv ℝ φ) x (e j) (e j)) • v x ∂volume) =
        ∫ x in U, φ x • h x ∂volume) :
    ∀ φ : Vec d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      let e := EuclideanSpace.basisFun (Fin d) ℝ
      (∫ x in U, (∑ j : Fin d, fderiv ℝ (fderiv ℝ φ) x (e j) (e j)) • (x i • v x) ∂volume) =
        ∫ x in U, φ x • (x i • h x + (2 : ℝ) • fderiv ℝ v x (e i)) ∂volume := by
  classical
  intro φ hφ hφc hφU
  let K := tsupport φ
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let L : Vec d →L[ℝ] ℝ := EuclideanSpace.proj i
  let ψ (x : Vec d) := L x * φ x
  let lap (f : Vec d → ℝ) (x : Vec d) := ∑ j : Fin d, fderiv ℝ (fderiv ℝ f) x (e j) (e j)
  let A (x : Vec d) := lap φ x • (L x • v x)
  let P (x : Vec d) := fderiv ℝ φ x (e i) • v x
  let Q (x : Vec d) := φ x • fderiv ℝ v x (e i)
  let H (x : Vec d) := (φ x * L x) • h x
  change (∫ x in U, A x ∂volume) =
    ∫ x in U, φ x • (L x • h x + (2 : ℝ) • fderiv ℝ v x (e i)) ∂volume
  have hψK : tsupport ψ ⊆ K := tsupport_mul_subset_right
  have hψ : ContDiff ℝ ∞ ψ := L.contDiff.mul hφ
  have htest := hweak ψ hψ (hφc.of_isClosed_subset (isClosed_tsupport ψ) hψK)
    (hψK.trans hφU)
  change (∫ x in U, lap ψ x • v x ∂volume) =
    ∫ x in U, ψ x • h x ∂volume at htest
  have hL : fderiv ℝ (L : Vec d → ℝ) = fun _ => L :=
    funext fun _ => L.hasFDerivAt.fderiv
  have hcoord (j : Fin d) : L (e j) = if j = i then 1 else 0 := by
    change (EuclideanSpace.basisFun (Fin d) ℝ j) i = _
    simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]
  have hlap (x : Vec d) : lap ψ x = L x * lap φ x + 2 * fderiv ℝ φ x (e i) := by
    have hp := sum_secondFDeriv_mul_apply_eq_cutoff (L : Vec d → ℝ) φ
      L.contDiff (hφ.of_le (by simp)) x
    change lap ψ x = L x * lap φ x +
      2 * (∑ j : Fin d, fderiv ℝ (L : Vec d → ℝ) x (e j) * fderiv ℝ φ x (e j)) +
      φ x * lap (L : Vec d → ℝ) x at hp
    have hs : (∑ j : Fin d, L (e j) * fderiv ℝ φ x (e j)) = fderiv ℝ φ x (e i) := by
      rw [Finset.sum_eq_single i]
      · rw [hcoord i, ite_eq_left rfl, one_mul]
      · intro j _ hji
        rw [hcoord j, ite_eq_right hji, zero_mul]
      · simp
    have hL₂ : fderiv ℝ (fderiv ℝ (L : Vec d → ℝ)) x = 0 := by
      rw [hL]
      simp [fderiv_const]
    have hz : lap (L : Vec d → ℝ) x = 0 := by
      dsimp only [lap]
      simp only [hL₂, zero_apply, Finset.sum_const_zero]
    simpa only [hL, hs, hz, mul_zero, add_zero] using hp
  have hD : ContinuousOn (fun x => fderiv ℝ v x (e i)) U :=
    fderiv_apply_continuousOn_of_contDiffOn_one hU hv (e i)
  have hibp := integral_smul_lineDeriv_eq_neg_fderiv_smul_of_tsupport_subset
    (μ := volume) (e i) hv.continuousOn hD
    (fun x hx => ((hv.contDiffAt (hU.mem_nhds hx)).differentiableAt
      one_ne_zero).hasFDerivAt.hasLineDerivAt (e i))
    (hφ.of_le (by simp)) hφc hφU
  change (∫ x, Q x ∂volume) = -(∫ x, P x ∂volume) at hibp
  have hInt {f : Vec d → F} (hs : support f ⊆ K) (hf : IntegrableOn f K volume) :
      IntegrableOn f U volume :=
    ((integrableOn_iff_integrable_of_support_subset hs).mp hf).restrict
  have hSet {f : Vec d → F} (hs : support f ⊆ K) :
      (∫ x in U, f x ∂volume) = ∫ x, f x ∂volume :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      notMem_support.mp (fun hx' => hx (hφU (hs hx')))
  have hContInt {f : Vec d → F} (hs : support f ⊆ K) (hf : ContinuousOn f U) :
      IntegrableOn f U volume :=
    hInt hs ((hf.mono hφU).integrableOn_compact hφc)
  have hP_support : support P ⊆ K :=
    (subset_tsupport P).trans ((tsupport_smul_subset_left _ _).trans
      (tsupport_fderiv_apply_subset ℝ (e i)))
  have hQ_support : support Q ⊆ K :=
    (subset_tsupport Q).trans (tsupport_smul_subset_left _ _)
  have hdφ : Continuous (fun x => fderiv ℝ φ x (e i)) :=
    ((hφ.of_le (by simp) : ContDiff ℝ 1 φ).continuous_fderiv one_ne_zero).clm_apply
      continuous_const
  have hP := hContInt hP_support (hdφ.continuousOn.smul hv.continuousOn)
  have hQ := hContInt hQ_support (hφ.continuous.continuousOn.smul hD)
  rw [← hSet hP_support, ← hSet hQ_support] at hibp
  have hA : IntegrableOn A U volume := by
    have hφ₂ : ContDiff ℝ 2 φ := hφ.of_le (by simp)
    have hφ₁ : ContDiff ℝ 1 (fderiv ℝ φ) := hφ₂.fderiv_right (by norm_num)
    have hφ₀ : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ φ)) := hφ₁.fderiv_right (by norm_num)
    have hlapc : Continuous (lap φ) := by
      apply continuous_finsetSum
      intro j _
      exact (hφ₀.continuous.clm_apply continuous_const).clm_apply continuous_const
    apply hContInt _ (hlapc.continuousOn.smul (L.continuous.continuousOn.smul hv.continuousOn))
    intro x hx
    by_contra hxK
    have hx' : x ∉ tsupport (fderiv ℝ φ) := fun h => hxK (tsupport_fderiv_subset ℝ h)
    have hz := fderiv_of_notMem_tsupport ℝ hx'
    apply mem_support.mp hx
    change lap φ x • (L x • v x) = 0
    simp only [lap, hz, zero_apply, Finset.sum_const_zero, zero_smul]
  have hH : IntegrableOn H U volume := by
    apply hInt
    · exact (subset_tsupport H).trans ((tsupport_smul_subset_left _ _).trans tsupport_mul_subset_left)
    · exact (hh.integrableOn_compact_subset hφU hφc).continuousOn_smul
        (hφ.continuous.mul L.continuous).continuousOn hφc
  have hleft (x : Vec d) : lap ψ x • v x = A x + (2 : ℝ) • P x := by
    simp only [A, P, hlap, add_smul, ← mul_smul]
    rw [mul_comm (L x)]
  have hright (x : Vec d) : ψ x • h x = H x := by
    simp only [ψ, H, mul_comm (L x)]
  have hsource (x : Vec d) :
      φ x • (L x • h x + (2 : ℝ) • fderiv ℝ v x (e i)) = H x + (2 : ℝ) • Q x := by
    simp only [H, Q, smul_add, ← mul_smul]
    rw [mul_comm (φ x) 2]
  have hP₂ : IntegrableOn (fun x => (2 : ℝ) • P x) U volume := hP.smul (2 : ℝ)
  have hQ₂ : IntegrableOn (fun x => (2 : ℝ) • Q x) U volume := hQ.smul (2 : ℝ)
  simp_rw [hleft, hright] at htest
  rw [integral_add hA hP₂, integral_smul] at htest
  simp_rw [hsource]
  rw [integral_add hH hQ₂, integral_smul, hibp, smul_neg, ← sub_eq_add_neg]
  exact eq_sub_of_add_eq htest

end Schauder
