import Schauder.Geometry.Link.Jacobi.LinkTranslationChartGeometry
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
/-! # Weak differentiation of a nondivergence equation on a Euclidean chart -/

open MeasureTheory Set Filter
open scoped Convolution Topology ContDiff
namespace Schauder.Analyticity
variable {n : ℕ}
/-- Mixed entries of the Hessian of a convolution can put one derivative on each factor. -/
private theorem weakCrossNeg {f g : Vec n → ℝ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (v w : Vec n) :
    (∫ x, fderiv ℝ f x v * fderiv ℝ g (-x) w) =
      ∫ x, fderiv ℝ f x w * fderiv ℝ g (-x) v := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hd := hfc.hasFDerivAt_convolution_left L hf hg.continuous.locallyIntegrable
    (μ := volume)
  have hdd := hgc.hasFDerivAt_convolution_right (L.precompL (Vec n))
    (hf.continuous_fderiv one_ne_zero).locallyIntegrable hg (0 : Vec n) (μ := volume)
  have hs := second_derivative_symmetric hd hdd w v
  simp only [convolution_precompR_apply (L.precompL (Vec n))
    (hf.continuous_fderiv one_ne_zero).locallyIntegrable (hgc.fderiv ℝ)
    (hg.continuous_fderiv one_ne_zero)] at hs
  have he (s t : Vec n) :
      (fderiv ℝ f ⋆[L.precompL (Vec n), volume] (fun y ↦ fderiv ℝ g y s)) 0 t =
        ∫ x, fderiv ℝ f x t * fderiv ℝ g (-x) s := by
    have hint := (hgc.fderiv_apply ℝ s).convolutionExists_right (L.precompL (Vec n))
      (hf.continuous_fderiv one_ne_zero).locallyIntegrable
      ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const) (0 : Vec n) (μ := volume)
    rw [convolution_def, ContinuousLinearMap.integral_apply hint]
    simp only [zero_sub]
    rfl
  exact (he w v).symm.trans (hs.trans (he v w))

/-- The mixed gradient pairing is symmetric for two compactly supported C¹ functions. -/
private theorem integral_gradient_swap {f g : Vec n → ℝ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (v w : Vec n) :
    (∫ x, fderiv ℝ f x v * fderiv ℝ g x w) =
      ∫ x, fderiv ℝ f x w * fderiv ℝ g x v := by
  let g' := fun x : Vec n ↦ g (-x)
  have hd (x z : Vec n) : fderiv ℝ g' (-x) z = -fderiv ℝ g x z := by
    have h := ((hg.differentiable one_ne_zero) (- -x)).hasFDerivAt.comp (-x)
      (hasFDerivAt_id (-x)).neg
    change fderiv ℝ (g ∘ fun y : Vec n ↦ -y) (-x) z = _
    rw [h.fderiv]
    simp
  have h := weakCrossNeg hf hfc (g := g') (hg.comp contDiff_id.neg)
    (hgc.comp_homeomorph (Homeomorph.neg (Vec n))) v w
  simpa only [hd, mul_neg, integral_neg, neg_inj] using h

/-- Localize the first factor by a cutoff equal to one near the support of the second. -/
private theorem integral_gradient_swap_on {U K : Set (Vec n)} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {f g : Vec n → ℝ}
    (hf : ContDiffOn ℝ 1 f U) (hg : ContDiff ℝ 1 g) (hgs : tsupport g ⊆ K)
    (v w : Vec n) :
    (∫ x in K, fderiv ℝ f x v * fderiv ℝ g x w) =
      ∫ x in K, fderiv ℝ f x w * fderiv ℝ g x v := by
  obtain ⟨χ, hχ, -, hχ₁, hχc, hχU⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one hU hKU
  let f' := fun x ↦ χ x * f x
  have hf' : ContDiff ℝ 1 f' :=
    hf.contDiff_smul_of_tsupport_subset hU ((hχ.of_le (by simp)).contDiffOn) hχU
  have hfc : HasCompactSupport f' := hχc.mul_right
  have hgc : HasCompactSupport g := hK.of_isClosed_subset (isClosed_tsupport _) hgs
  have hreplace (s t : Vec n) :
      (∫ x in K, fderiv ℝ f x s * fderiv ℝ g x t) =
        ∫ x, fderiv ℝ f' x s * fderiv ℝ g x t := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
      (f := fun x ↦ fderiv ℝ f' x s * fderiv ℝ g x t) (fun x hx ↦ by
        rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (hgs h))]
        simp)]
    apply setIntegral_congr_fun hK.measurableSet
    intro x hx
    have he : f' =ᶠ[𝓝 x] f := (hχ₁ x hx).mono fun y hy ↦ by simp [f', hy]
    change fderiv ℝ f x s * _ = fderiv ℝ f' x s * _
    rw [he.fderiv_eq (𝕜 := ℝ)]
  rw [hreplace, hreplace]
  exact integral_gradient_swap hf' hfc hg hgc v w

/-- A C² solution of a scalar nondivergence equation satisfies the differentiated
divergence equation against every C¹ test compactly supported in the chart. The
forcing acts on the derivative of the test, so it needs no classical derivative. -/
theorem integral_chart_differentiated_nondivergence
    {U : Set (Vec n)} (hU : IsOpen U) {u F : Vec n → ℝ}
    {a : Fin n → Fin n → Vec n → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (ha : ∀ i j, ContDiffOn ℝ 1 (a i j) U)
    (heq : ∀ x ∈ U, (∑ i, ∑ j, a i j x * chartPartial i (chartPartial j u) x) = F x)
    (k : Fin n) {φ : Vec n → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    (∫ x in U, ∑ i, ∑ j, a i j x * chartPartial j (chartPartial k u) x * chartPartial i φ x) =
      ∫ x in U, F x * chartPartial k φ x + (∑ i, ∑ j,
        (chartPartial k (a i j) x * chartPartial i (chartPartial j u) x -
         chartPartial i (a i j) x * chartPartial j (chartPartial k u) x)) * φ x := by
  let K := tsupport φ
  have hK : IsCompact K := hc
  have hu₁ (j : Fin n) : ContDiffOn ℝ 1 (chartPartial j u) U :=
    (hu.fderiv_of_isOpen hU (m := 1) (by norm_num)).clm_apply contDiffOn_const
  have hD {f : Vec n → ℝ} (h : ContDiffOn ℝ 1 f U) (s : Fin n) :
      ContinuousOn (chartPartial s f) K :=
    ((h.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).mono hs
  let H (i j : Fin n) := chartPartial i (chartPartial j u)
  have hH (i j : Fin n) : ContinuousOn (H i j) K := hD (hu₁ j) i
  let L (i j : Fin n) (x : Vec n) := a i j x * H j k x * chartPartial i φ x
  let R (i j : Fin n) (x : Vec n) := a i j x * H i j x * chartPartial k φ x +
    (chartPartial k (a i j) x * H i j x - chartPartial i (a i j) x * H j k x) * φ x
  have hL (i j : Fin n) : ContinuousOn (L i j) K :=
    ((((ha i j).continuousOn.mono hs).mul (hH j k)).mul (hD hφ.contDiffOn i))
  have hR (i j : Fin n) : ContinuousOn (R i j) K :=
    ((((ha i j).continuousOn.mono hs).mul (hH i j)).mul (hD hφ.contDiffOn k)).add
      ((((hD (ha i j) k).mul (hH i j)).sub ((hD (ha i j) i).mul (hH j k))).mul
        hφ.continuous.continuousOn)
  have hentry (i j : Fin n) : (∫ x in K, L i j x) = ∫ x in K, R i j x := by
    let g := fun x ↦ a i j x * φ x
    have hg : ContDiff ℝ 1 g := (ContinuousLinearMap.mul ℝ ℝ).contDiff_of_tsupport_subset_right
      (ha i j) hφ.contDiffOn hU hs
    have hswap := integral_gradient_swap_on hU hK hs (hu₁ j) hg tsupport_mul_subset_right
      (EuclideanSpace.single k 1) (EuclideanSpace.single i 1)
    change (∫ x in K, H k j x * chartPartial i g x) =
      ∫ x in K, H i j x * chartPartial k g x at hswap
    have hprod (s : Fin n) (x : Vec n) (hx : x ∈ K) :
        chartPartial s g x = a i j x * chartPartial s φ x + chartPartial s (a i j) x * φ x :=
      chartPartial_smul ((hφ.differentiable one_ne_zero) x)
        (((ha i j).contDiffAt (hU.mem_nhds (hs hx))).differentiableAt one_ne_zero) s
    let M := fun x ↦ chartPartial i (a i j) x * H j k x * φ x
    have hM : IntegrableOn M K := (((hD (ha i j) i).mul (hH j k)).mul
      hφ.continuous.continuousOn).integrableOn_compact hK
    apply add_right_cancel (b := ∫ x in K, M x)
    rw [← integral_add ((hL i j).integrableOn_compact hK) hM,
      ← integral_add ((hR i j).integrableOn_compact hK) hM]
    calc
      _ = ∫ x in K, H k j x * chartPartial i g x := by
        apply setIntegral_congr_fun hK.measurableSet
        intro x hx
        dsimp only
        rw [hprod i x hx]
        have hsym : H k j x = H j k x := chartPartial_comm (hu.contDiffAt (hU.mem_nhds (hs hx))) k j
        dsimp only [L, M]
        rw [hsym]
        ring
      _ = _ := hswap
      _ = _ := by
        apply setIntegral_congr_fun hK.measurableSet
        intro x hx
        dsimp only
        rw [hprod k x hx]
        dsimp only [R, M]
        ring
  have hsum (T : Fin n → Fin n → Vec n → ℝ) (hT : ∀ i j, ContinuousOn (T i j) K) :
      (∫ x in K, ∑ i, ∑ j, T i j x) = ∑ i, ∑ j, ∫ x in K, T i j x := by
    rw [integral_finsetSum _ (fun i _ ↦
      (continuousOn_finsetSum _ fun j _ ↦ hT i j).integrableOn_compact hK)]
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦
      (hT i j).integrableOn_compact hK
  have hzero (s : Fin n) (x : Vec n) (hx : x ∉ K) : chartPartial s φ x = 0 := by
    simp [chartPartial, fderiv_of_notMem_tsupport ℝ hx]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hs
    (fun x hx ↦ by simp only [hzero _ x hx.2, mul_zero, Finset.sum_const_zero]),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hs
    (fun x hx ↦ by simp [hzero _ x hx.2, image_eq_zero_of_notMem_tsupport hx.2])]
  change (∫ x in K, ∑ i, ∑ j, L i j x) = _
  rw [hsum L hL]
  simp_rw [hentry]
  rw [← hsum R hR]
  apply setIntegral_congr_fun hK.measurableSet
  intro x hx
  dsimp only
  rw [← heq x (hs hx)]
  simp only [R, H, Finset.sum_add_distrib, Finset.sum_mul]
end Schauder.Analyticity
