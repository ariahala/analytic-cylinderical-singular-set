import Schauder.Geometry.Link.Jacobi.LinkTranslationCoefficients
import Schauder.Geometry.Link.Jacobi.LinkTranslationCodazziTrace
import Schauder.Geometry.Link.Spectral.LinkExceptionalTranslations

/-! The projected ambient translations solve the zero-eigenvalue Jacobi equation. -/

namespace Schauder

open Filter
open scoped ContDiff InnerProductSpace Matrix Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem sum_frame_inner_smul (A : LinkAtlas l Γ) {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source) (F G : Fin l → Vec d) (v : Vec d) :
    let x := A.param i
    let C := projectedChartCoeff x p
    (∑ a : Fin d, ⟪∑ j, C j a • F j, v⟫_ℝ • (∑ k, C k a • G k)) =
      ∑ j : Fin l, ∑ k : Fin l,
        (linkChartMetric x p)⁻¹ j k • (⟪F j, v⟫_ℝ • G k) := by
  intro x C
  let M (a : Fin d) (j k : Fin l) : Vec d :=
    (C j a * ⟪F j, v⟫_ℝ * C k a) • G k
  calc
    _ = ∑ a : Fin d, ∑ k : Fin l, ∑ j : Fin l, M a j k := by
      simp only [M, sum_inner, real_inner_smul_left, Finset.smul_sum, smul_smul,
        Finset.sum_mul, Finset.sum_smul]
    _ = ∑ k : Fin l, ∑ a : Fin d, ∑ j : Fin l, M a j k := Finset.sum_comm
    _ = ∑ k : Fin l, ∑ j : Fin l, ∑ a : Fin d, M a j k :=
      Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ j : Fin l, ∑ k : Fin l, ∑ a : Fin d, M a j k := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      have h (a : Fin d) : C j a * ⟪F j, v⟫_ℝ * C k a =
          (C j a * C k a) * ⟪F j, v⟫_ℝ := by ring
      have hC : (∑ a : Fin d, C j a * C k a) = (linkChartMetric x p)⁻¹ j k :=
        A.sum_projectedChartCoeff_mul hp j k
      simp only [M, h, ← Finset.sum_smul, ← Finset.sum_mul, hC, smul_smul]

private theorem jacobiPotential_eq_coord (A : LinkAtlas l Γ)
    (i : Fin A.count) (p : (A.param i).source) (v : Vec d) :
    let x := A.param i
    let H := (linkChartMetric x p.val)⁻¹
    let B (a b : Fin l) := linkSecondFormCoordChart x a b p.val
    (∑ a : Fin d, ∑ b : Fin d,
      ⟪linkSecondFormFrame A i p a b, v⟫_ℝ • linkSecondFormFrame A i p a b) =
      ∑ a : Fin l, ∑ b : Fin l, H a b • (∑ j : Fin l,
        (∑ k : Fin l, H j k * ⟪B a k, v⟫_ℝ) • B b j) := by
  intro x H B
  let C := projectedChartCoeff x p.val
  let F (b : Fin d) (j : Fin l) := ∑ k : Fin l, C k b • B j k
  have hF (a b : Fin d) : linkSecondFormFrame A i p a b = ∑ j, C j a • F b j := by
    unfold linkSecondFormFrame
    simp only [F, Finset.smul_sum, smul_smul]
    rfl
  have h₁ (j k : Fin l) :
      (∑ b : Fin d, ⟪F b j, v⟫_ℝ • F b k) =
        ∑ h : Fin l, ∑ r : Fin l, H h r • (⟪B j h, v⟫_ℝ • B k r) := by
    exact sum_frame_inner_smul A p.property (B j) (B k) v
  have h₂ (j k : Fin l) :
      (∑ h : Fin l, ∑ r : Fin l, H h r • (⟪B j h, v⟫_ℝ • B k r)) =
        ∑ r : Fin l, (∑ h : Fin l, H r h * ⟪B j h, v⟫_ℝ) • B k r := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hsymm : H h r = H r h := by
      change (linkChartMetric x p.val)⁻¹ h r = (linkChartMetric x p.val)⁻¹ r h
      rw [← A.sum_projectedChartCoeff_mul p.property h r, ← A.sum_projectedChartCoeff_mul p.property r h]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hsymm, smul_smul]
  simp only [hF]
  rw [Finset.sum_comm]
  have hS (b : Fin d) :
      (∑ a : Fin d, ⟪∑ j, C j a • F b j, v⟫_ℝ • (∑ k, C k a • F b k)) =
        ∑ j : Fin l, ∑ k : Fin l, H j k • (⟪F b j, v⟫_ℝ • F b k) :=
    sum_frame_inner_smul A p.property (F b) (F b) v
  simp only [hS]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.smul_sum, h₁, h₂]

private theorem neg_linkChartJet_two_translation (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) {p : Vec l}
    (hp : p ∈ (A.param i).source) (v : Vec d) (I : Fin 2 → Fin l) :
    let x := A.param i
    let a := I 0
    let b := I 1
    let B (j k : Fin l) := linkSecondFormCoordChart x j k p
    let T (j : Fin l) (q : Vec l) := linkTangentCoeff x q v j
    (-linkChartJet x (linkTranslationSection A hsphere v).val 2 p I) =
      (∑ j : Fin l, (chartPartial a (T j) p +
        ∑ k : Fin l, linkChristoffel x p a k j * T k p) • B b j) +
      ∑ j : Fin l, T j p • linkSecondFormCoordDerivative x p a b j := by
  intro x a b B T
  let P (q : Vec l) := (sphericalNormalFiber Γ (x q)).starProjection
  let Bf := linkSecondFormCoordChart x
  let W (j : Fin l) (q : Vec l) := ∑ k : Fin l, T k q • Bf j k q
  let D (j : Fin l) (q : Vec l) := P q (chartPartial j (fun t => P t v) q)
  have hW (j : Fin l) {q : Vec l} (hq : q ∈ x.source) : D j q = -W j q :=
    A.normalProjection_chartPartial_translation hsphere hq v j
  have hNear : D b =ᶠ[𝓝 p] fun q => -W b q := by
    filter_upwards [x.open_source.mem_nhds hp] with q hq using hW b hq
  have hT (j : Fin l) : DifferentiableAt ℝ (T j) p :=
    (A.contDiffAt_linkTangentCoeff hp 1 v j).differentiableAt (by norm_num)
  have hB (j k : Fin l) : DifferentiableAt ℝ (Bf j k) p :=
    (A.contDiffAt_linkSecondFormCoordChart hsphere hp 1 j k).differentiableAt (by norm_num)
  have hneg : chartPartial a (fun q => -W b q) p = -chartPartial a (W b) p := by
    unfold chartPartial
    rw [fderiv_fun_neg]
    rfl
  have hFix (j : Fin l) : P p (B b j) = B b j :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
  rw [linkChartJet_two_eq]
  change -(P p (chartPartial a (D b) p) -
    ∑ j, linkChristoffel x p a b j • D j p) = _
  rw [chartPartial_congr_eventuallyEq hNear a, hneg, map_neg]
  simp only [hW _ hp, smul_neg, Finset.sum_neg_distrib, neg_sub_neg, neg_sub, W]
  have hDiff : P p (chartPartial a (fun q => ∑ j, T j q • Bf b j q) p) =
      ∑ j, (T j p • P p (chartPartial a (Bf b j) p) + chartPartial a (T j) p • B b j) := by
    rw [chartPartial_sum (f := fun j q => T j q • Bf b j q) (fun j => (hT j).smul (hB b j)) a, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [chartPartial_smul (hB b j) (hT j) a, map_add, map_smul, map_smul]
    exact congrArg (_ + ·) (congrArg (_ • ·) (hFix j))
  rw [hDiff]
  let G := linkChristoffel x p
  have hC₁ : (∑ j : Fin l, T j p • (∑ k : Fin l, G a b k • B k j)) =
      ∑ k : Fin l, G a b k • (∑ j : Fin l, T j p • B k j) := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
      congrArg (· • _) (mul_comm _ _)
  have hC₂ : (∑ j : Fin l, T j p • (∑ k : Fin l, G a j k • B b k)) =
      ∑ k : Fin l, (∑ j : Fin l, G a j k * T j p) • B b k := by
    simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
      congrArg (· • _) (mul_comm _ _)
  have hD (j : Fin l) : linkSecondFormCoordDerivative x p a b j =
      P p (chartPartial a (Bf b j) p) - (∑ k, G a b k • B k j) -
        ∑ k, G a j k • B b k := rfl
  simp only [hD, add_smul, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  change (∑ j, T j p • P p (chartPartial a (Bf b j) p)) +
      (∑ j, chartPartial a (T j) p • B b j) -
      (∑ j, G a b j • (∑ k, T k p • B j k)) =
    ((∑ j, chartPartial a (T j) p • B b j) + (∑ j, (∑ k, G a k j * T k p) • B b j)) +
      ((∑ j, T j p • P p (chartPartial a (Bf b j) p)) -
        (∑ j, T j p • (∑ k, G a b k • B k j)) -
        (∑ j, T j p • (∑ k, G a j k • B b k)))
  rw [hC₁, hC₂]
  abel

/-- An ambient translation projected to the spherical normal bundle is a
Jacobi field on a minimal spherical link. -/
theorem satisfies_link_eigen_equation_translation (A : LinkAtlas l Γ)
    (hmin : is_minimal_spherical_link A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (v : Vec d) : satisfies_link_eigen_equation A 0 (linkTranslationSection A hsphere v) := by
  classical
  intro i p
  let x := A.param i
  let H := (linkChartMetric x p.val)⁻¹
  let σ := (sphericalNormalFiber Γ (x p)).starProjection v
  let B (a b : Fin l) := linkSecondFormCoordChart x a b p.val
  let T (j : Fin l) := linkTangentCoeff x p.val v j
  let K (a b : Fin l) := linkSecondFormCoordDerivative x p.val a b
  let R := ⟪(x p).val, v⟫_ℝ
  let U := linkTranslationSection A hsphere v
  have hK : (∑ a : Fin l, ∑ b : Fin l, H a b • (∑ j : Fin l, T j • K a b j)) = 0 := by
    simp only [Finset.smul_sum]
    calc
      _ = ∑ a : Fin l, ∑ j : Fin l, ∑ b : Fin l, H a b • T j • K a b j :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ j : Fin l, ∑ a : Fin l, ∑ b : Fin l, H a b • T j • K a b j :=
        Finset.sum_comm
      _ = ∑ j : Fin l, T j • (∑ a : Fin l, ∑ b : Fin l, H a b • K a b j) := by
        simp only [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => smul_comm _ _ _
      _ = 0 := Finset.sum_eq_zero fun j _ => by
        have ht := A.trace_linkSecondFormCoordDerivative_eq_zero_of_minimal hmin hsphere p.property j
        change (∑ a : Fin l, ∑ b : Fin l, H a b • K a b j) = 0 at ht
        rw [ht, smul_zero]
  have hB : (∑ a : Fin l, ∑ b : Fin l, H a b • B b a) = 0 := by
    have hsymm (a b : Fin l) : B b a = B a b := by
      unfold B linkSecondFormCoordChart
      rw [A.chartPartial_linkChartVector_symm p.property b a]
    calc
      _ = ∑ a : Fin l, ∑ b : Fin l, H a b • B a b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          congrArg (H a b • ·) (hsymm a b)
      _ = linkMeanCurvatureTrace A i p := (A.linkMeanCurvatureTrace_eq_coord i p).symm
      _ = 0 := hmin.2.2 i p
  have hE (a b : Fin l) :
      (∑ j : Fin l, (R * (Pi.single a (1 : ℝ) : Fin l → ℝ) j) • B b j) = R • B b a := by
    simp only [← smul_smul, ← Finset.smul_sum]
    congr 1
    rw [Finset.sum_eq_single a]
    · rw [Pi.single_eq_same, one_smul]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, zero_smul]
    · intro ha
      exact False.elim (ha (Finset.mem_univ a))
  have hL : -linkNormalLaplacianAt A U i p =
      ∑ a : Fin l, ∑ b : Fin l, H a b •
        (∑ j : Fin l, (∑ k : Fin l, H j k * ⟪B a k, σ⟫_ℝ) • B b j) := by
    rw [A.linkNormalLaplacianAt_trace, ← Finset.sum_neg_distrib]
    have hJ (I : Fin 2 → Fin l) :
        -(H (I 0) (I 1) • linkChartJet x U.val 2 p.val I) =
          H (I 0) (I 1) •
           ((∑ j : Fin l,
             ((∑ k : Fin l, H j k * ⟪B (I 0) k, σ⟫_ℝ) -
                R * (Pi.single (I 0) (1 : ℝ) : Fin l → ℝ) j) • B (I 1) j) +
            ∑ j : Fin l, T j • K (I 0) (I 1) j) := by
      rw [← smul_neg, neg_linkChartJet_two_translation A hsphere i p.property v I]
      simp only [A.chartPartial_linkTangentCoeff_add_christoffel hsphere p.property v, H, B, T, K,
        σ, R, x]
    change (∑ I : Fin 2 → Fin l, -(H (I 0) (I 1) • linkChartJet x U.val 2 p.val I)) = _
    simp only [hJ]
    let f (ab : Fin l × Fin l) : Vec d :=
      H ab.1 ab.2 •
        ((∑ j : Fin l, ((∑ k : Fin l, H j k * ⟪B ab.1 k, σ⟫_ℝ) -
          R * (Pi.single ab.1 (1 : ℝ) : Fin l → ℝ) j) • B ab.2 j) +
          ∑ j : Fin l, T j • K ab.1 ab.2 j)
    have hf : (∑ I : Fin 2 → Fin l, f (I 0, I 1)) =
        ∑ a : Fin l, ∑ b : Fin l, f (a, b) :=
      (Fintype.sum_equiv (finTwoArrowEquiv (Fin l)).symm f
        (fun I => f (I 0, I 1)) (fun ⟨a, b⟩ => rfl)).symm.trans (Fintype.sum_prod_type f)
    change (∑ I : Fin 2 → Fin l, f (I 0, I 1)) = _
    rw [hf]
    simp only [f, sub_smul, Finset.sum_sub_distrib,
      hE, smul_add, smul_sub, Finset.sum_add_distrib, hK, add_zero]
    rw [show (∑ a : Fin l, ∑ b : Fin l, H a b • (R • B b a)) =
        R • (∑ a : Fin l, ∑ b : Fin l, H a b • B b a) by
      simp only [Finset.smul_sum, smul_comm (H _ _) R], hB, smul_zero, sub_zero]
  have hP := jacobiPotential_eq_coord A i p σ
  change -(linkNormalLaplacianAt A U i p +
    ∑ a : Fin d, ∑ b : Fin d, ⟪linkSecondFormFrame A i p a b, σ⟫_ℝ •
      linkSecondFormFrame A i p a b) = (0 : ℝ) • σ
  rw [neg_add, hP, ← hL, add_neg_cancel, zero_smul]

/-- Every translation jet belongs to the zero eigenspace. -/
theorem linkTranslationJets_subset_zeroEigenJets (A : LinkAtlas l Γ)
    (hmin : is_minimal_spherical_link A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    linkTranslationJets A ⊆ linkEigenJets A 0 := by
  rw [linkTranslationJets_eq_range A hsphere]
  rintro _ ⟨v, rfl⟩
  refine ⟨linkTranslationSection A hsphere v,
    satisfies_link_eigen_equation_translation A hmin hsphere v, ?_⟩
  exact ae_smoothLinkSobolev A hsphere (linkTranslationSection A hsphere v)

end

end Schauder
