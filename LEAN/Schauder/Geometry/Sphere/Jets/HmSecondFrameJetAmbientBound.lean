import Schauder.Geometry.Sphere.Jets.HmAmbientTangentSecondChartJet
import Schauder.Geometry.Sphere.Jets.HmProjectedAmbientChartGradient
import Schauder.Geometry.Sphere.Jets.HmFrameDirectionReconstruction

namespace Schauder

open Bundle Manifold Module TauCeti.Manifold
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix Topology

noncomputable section

set_option maxHeartbeats 2000000 in
theorem LinkAtlas.norm_hmFrameJet_two_le_ambient
    (P : LinkAtlas 2 hmSphere) (F : Vec 3 → Vec 3)
    (hF : ContDiff ℝ 2 F)
    (ht : ∀ θ : hmSphere, hmTangentProjection θ (F θ.val) = F θ.val)
    (i : Fin P.count) {p : Vec 2} (hp : p ∈ (P.param i).source)
    (a : Fin 2 → Fin 3) :
    let x : Vec 2 → hmSphere := P.param i
    let θ := (x p).val
    ‖∑ I : Fin 2 → Fin 2,
      (∏ b : Fin 2, projectedChartCoeff x p (I b) (a b)) •
        hmChartJet x (fun z => F z.val) 2 p I‖ ≤
      ‖fderiv ℝ (fderiv ℝ F) θ‖ + 2 * ‖fderiv ℝ F θ‖ := by
  intro x θ
  let η := (P.param i) p
  let z (q : Vec 2) := ((P.param i) q).val
  let J := fderiv ℝ z p
  let V (j : Fin 2) := linkChartVector x j p
  let D := fderiv ℝ F θ
  let L := fderiv ℝ (fderiv ℝ F) θ
  let Q : Vec 3 →ₗ[ℝ] Vec 3 :=
    { toFun := hmTangentProjection η
      map_add' := by
        intro u v
        simp only [hmTangentProjection, inner_add_left, add_smul]
        abel
      map_smul' := by
        intro c u
        change hmTangentProjection η (c • u) = c • hmTangentProjection η u
        simp only [hmTangentProjection, real_inner_smul_left, smul_sub, smul_smul] }
  have hsphere (y : hmSphere) : ‖y.val‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp y.property
  have hnθ : ‖θ‖ = 1 := hsphere η
  have hunit : ⟪θ, θ⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hnθ, one_pow]
  have hQorth (u : Vec 3) : ⟪Q u, θ⟫_ℝ = 0 := by
    change ⟪u - ⟪u, θ⟫_ℝ • θ, θ⟫_ℝ = 0
    rw [inner_sub_left, real_inner_smul_left, hunit, mul_one, sub_self]
  have hQnorm (u : Vec 3) : ‖Q u‖ ≤ ‖u‖ := by
    have hsq : ‖Q u‖ ^ 2 = ‖u‖ ^ 2 - ⟪u, θ⟫_ℝ ^ 2 := by
      calc
        ‖Q u‖ ^ 2 = ⟪Q u, Q u⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪Q u, u⟫_ℝ := by
          change ⟪Q u, u - ⟪u, θ⟫_ℝ • θ⟫_ℝ = _
          rw [inner_sub_right, real_inner_smul_right, hQorth, mul_zero, sub_zero]
        _ = _ := by
          change ⟪u - ⟪u, θ⟫_ℝ • θ, u⟫_ℝ = _
          rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
            real_inner_comm θ u]
          simp only [pow_two]
    by_contra! h
    have hpos := mul_pos (sub_pos.mpr h)
      (add_pos_of_pos_of_nonneg (lt_of_le_of_lt (norm_nonneg u) h) (norm_nonneg u))
    nlinarith only [hsq, hpos, sq_nonneg ⟪u, θ⟫_ℝ]

  have hz : HasFDerivAt z J p :=
    ((P.smooth_param i 1).contDiffAt ((P.param i).open_source.mem_nhds hp)).differentiableAt
      (by norm_num) |>.hasFDerivAt

  let u (c : Fin 3) : Vec 3 := EuclideanSpace.single c 1
  have hcoord (c : Fin 3) (y : Vec 3) : ⟪y, u c⟫_ℝ = y c := by
    calc
      ⟪y, u c⟫_ℝ = ⟪u c, y⟫_ℝ := real_inner_comm (u c) y
      _ = y c := by
        first
        | solve | simp [u]
        | solve | simp [u, EuclideanSpace.inner_single_left]
        | simp [u, PiLp.inner_apply, EuclideanSpace.single_apply]
  have hnu (c : Fin 3) : ‖u c‖ ≤ 1 := by
    have hs : ‖u c‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hcoord]
      simp [u]
    nlinarith only [hs, norm_nonneg (u c)]
  let c (j b : Fin 2) := projectedChartCoeff x p j (a b)
  let W (b : Fin 2) : Vec 3 := Q (u (a b))
  have hW (b : Fin 2) : (∑ j : Fin 2, c j b • V j) = W b :=
    P.sum_projectedChartCoeff_smul_chartVector_eq_hmTangentProjection hp (a b)

  -- Differentiate tangency to replace the projection term by a first derivative.
  have htan (y : hmSphere) : ⟪F y.val, y.val⟫_ℝ = 0 := by
    have heq : F y.val - ⟪F y.val, y.val⟫_ℝ • y.val = F y.val := ht y
    have hzero : ⟪F y.val, y.val⟫_ℝ • y.val = 0 := sub_eq_self.mp heq
    have h := congrArg (fun v : Vec 3 => ‖v‖) hzero
    rw [norm_smul, hsphere y, mul_one, norm_zero, Real.norm_eq_abs] at h
    exact abs_eq_zero.mp h
  have hF₂ : ContDiffAt ℝ 2 F θ := hF.contDiffAt
  have hDF : HasFDerivAt F D θ :=
    (hF₂.differentiableAt (by norm_num)).hasFDerivAt
  have hDL : HasFDerivAt (fderiv ℝ F) L θ :=
    ((hF₂.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  have htanD (j : Fin 2) : ⟪F θ, V j⟫_ℝ = -⟪D (V j), θ⟫_ℝ := by
    let S : Vec 3 →L[ℝ] Vec 3 →L[ℝ] ℝ := innerSL ℝ
    have hFz : HasFDerivAt (fun q => F (z q)) (D.comp J) p := hDF.comp p hz
    have hs := (S.hasFDerivAt.comp p hFz).clm_apply hz
    have h := congrArg (fun T : Vec 2 →L[ℝ] ℝ => T (EuclideanSpace.single j 1)) hs.fderiv
    change fderiv ℝ (fun q => ⟪F (z q), z q⟫_ℝ) p (EuclideanSpace.single j 1) =
      ⟪F θ, V j⟫_ℝ + ⟪D (V j), θ⟫_ℝ at h
    have heq : (fun q => ⟪F (z q), z q⟫_ℝ) = fun _ : Vec 2 => (0 : ℝ) :=
      funext fun q => htan ((P.param i) q)
    have hconst : HasFDerivAt (fun _ : Vec 2 => (0 : ℝ)) (0 : Vec 2 →L[ℝ] ℝ) p :=
      hasFDerivAt_const _ _
    have hzero := hconst.fderiv
    rw [heq, hzero, ContinuousLinearMap.zero_apply] at h
    linarith only [h]

  let H (v w : Vec 3) : Vec 3 := Q (L v w)
  let A (v w : Vec 3) : Vec 3 := ⟪v, w⟫_ℝ • Q (D θ)
  let R (v w : Vec 3) : Vec 3 := ⟪D w, θ⟫_ℝ • v
  let B (v w : Vec 3) : Vec 3 := H v w - A v w - R v w
  have hFixed (v w : Vec 3) :
      fderiv ℝ (fun y => fderiv ℝ F y w) θ v = L v w :=
    congrArg (fun T : Vec 3 →L[ℝ] Vec 3 => T v)
      ((ContinuousLinearMap.apply ℝ (Vec 3) w).hasFDerivAt.comp θ hDL).fderiv
  have hjet (I : Fin 2 → Fin 2) :
      hmChartJet x (fun y => F y.val) 2 p I = B (V (I 0)) (V (I 1)) := by
    have hI : I = Fin.cases (I 0) (fun _ => I 1) := by
      funext j
      fin_cases j <;> rfl
    have h := P.hmChartJet_two_ambient_tangent i hp F htan hF₂ (I 0) (I 1)
    rw [← hI] at h
    change hmChartJet x (fun y => F y.val) 2 p I =
      Q (fderiv ℝ (fun y => fderiv ℝ F y (V (I 1))) θ (V (I 0))) -
        ⟪V (I 0), V (I 1)⟫_ℝ • Q (D θ) + ⟪F θ, V (I 1)⟫_ℝ • V (I 0) at h
    rw [hFixed, htanD, neg_smul, ← sub_eq_add_neg] at h
    exact h

  -- Keep the principal term and the two corrections linear in each slot separately.
  let H₀ (w : Vec 3) : Vec 3 →ₗ[ℝ] Vec 3 :=
    { toFun := fun v => H v w
      map_add' := by
        intro v v'
        change H (v + v') w = H v w + H v' w
        simp only [H, map_add, ContinuousLinearMap.add_apply]
      map_smul' := by
        intro s v
        change H (s • v) w = s • H v w
        simp only [H, map_smul, ContinuousLinearMap.smul_apply] }
  let H₁ (v : Vec 3) : Vec 3 →ₗ[ℝ] Vec 3 :=
    { toFun := H v
      map_add' := by
        intro w w'
        change H v (w + w') = H v w + H v w'
        simp only [H, map_add]
      map_smul' := by
        intro s w
        change H v (s • w) = s • H v w
        simp only [H, map_smul] }
  let A₀ (w : Vec 3) : Vec 3 →ₗ[ℝ] Vec 3 :=
    { toFun := fun v => A v w
      map_add' := by
        intro v v'
        change A (v + v') w = A v w + A v' w
        simp only [A, inner_add_left, add_smul]
      map_smul' := by
        intro s v
        change A (s • v) w = s • A v w
        simp only [A, real_inner_smul_left, mul_smul] }
  let A₁ (v : Vec 3) : Vec 3 →ₗ[ℝ] Vec 3 :=
    { toFun := A v
      map_add' := by
        intro w w'
        change A v (w + w') = A v w + A v w'
        simp only [A, inner_add_right, add_smul]
      map_smul' := by
        intro s w
        change A v (s • w) = s • A v w
        simp only [A, real_inner_smul_right, mul_smul] }
  let R₀ (w : Vec 3) : Vec 3 →ₗ[ℝ] Vec 3 :=
    { toFun := fun v => R v w
      map_add' := by
        intro v v'
        change R (v + v') w = R v w + R v' w
        simp only [R, smul_add]
      map_smul' := by
        intro s v
        change R (s • v) w = s • R v w
        simp only [R, smul_smul, mul_comm] }
  let R₁ (v : Vec 3) : Vec 3 →ₗ[ℝ] Vec 3 :=
    { toFun := R v
      map_add' := by
        intro w w'
        change R v (w + w') = R v w + R v w'
        simp only [R, map_add, inner_add_left, add_smul]
      map_smul' := by
        intro s w
        change R v (s • w) = s • R v w
        simp only [R, map_smul, real_inner_smul_left, mul_smul] }
  let slotEquiv : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
    { toFun := fun I => (I 0, I 1)
      invFun := fun jk => Fin.cases jk.1 (fun _ => jk.2)
      left_inv := by
        intro I
        funext j
        fin_cases j <;> rfl
      right_inv := by
        rintro ⟨j, k⟩
        rfl }
  have hslots (T : Vec 3 → Vec 3 → Vec 3)
      (T₀ T₁ : Vec 3 → Vec 3 →ₗ[ℝ] Vec 3)
      (h₀ : ∀ v w, T₀ w v = T v w) (h₁ : ∀ v w, T₁ v w = T v w) :
      (∑ I : Fin 2 → Fin 2, (∏ b : Fin 2, c (I b) b) • T (V (I 0)) (V (I 1))) =
        T (W 0) (W 1) := by
    simp only [Fin.prod_univ_two]
    calc
      _ = ∑ jk : Fin 2 × Fin 2, (c jk.1 0 * c jk.2 1) • T (V jk.1) (V jk.2) :=
        Fintype.sum_equiv slotEquiv _ _ (fun _ => rfl)
      _ = ∑ j : Fin 2, c j 0 • (∑ k : Fin 2, c k 1 • T (V j) (V k)) := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.smul_sum, smul_smul]
      _ = ∑ j : Fin 2, c j 0 • T (V j) (W 1) := by
        apply Finset.sum_congr rfl
        intro j _
        apply congrArg (fun y : Vec 3 => c j 0 • y)
        simp only [← h₁]
        rw [← hW 1, map_sum]
        simp only [map_smul]
      _ = T (W 0) (W 1) := by
        simp only [← h₀]
        rw [← hW 0, map_sum]
        simp only [map_smul]
  have hprincipal := hslots H H₀ H₁ (fun _ _ => rfl) (fun _ _ => rfl)
  have hmetric := hslots A A₀ A₁ (fun _ _ => rfl) (fun _ _ => rfl)
  have hradial := hslots R R₀ R₁ (fun _ _ => rfl) (fun _ _ => rfl)
  have hcontract :
      (∑ I : Fin 2 → Fin 2, (∏ b : Fin 2, c (I b) b) •
        hmChartJet x (fun y => F y.val) 2 p I) = B (W 0) (W 1) := by
    simp only [hjet, B, smul_sub, Finset.sum_sub_distrib]
    rw [hprincipal, hmetric, hradial]

  -- Estimate only the two reconstructed directions, not the chart coefficients.
  have hWnorm (b : Fin 2) : ‖W b‖ ≤ 1 :=
    (hQnorm (u (a b))).trans (hnu (a b))
  have hclm (T : Vec 3 →L[ℝ] Vec 3) (v : Vec 3) (hv : ‖v‖ ≤ 1) :
      ‖T v‖ ≤ ‖T‖ :=
    (T.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg T) hv)
  have hH : ‖Q (L (W 0) (W 1))‖ ≤ ‖L‖ := by
    calc
      ‖Q (L (W 0) (W 1))‖ ≤ ‖L (W 0) (W 1)‖ := hQnorm _
      _ ≤ ‖L (W 0)‖ := hclm (L (W 0)) (W 1) (hWnorm 1)
      _ ≤ ‖L‖ * ‖W 0‖ := L.le_opNorm (W 0)
      _ ≤ ‖L‖ := mul_le_of_le_one_right (norm_nonneg L) (hWnorm 0)
  have hg : |⟪W 0, W 1⟫_ℝ| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hWnorm 1)).trans (hWnorm 0))
  have hA : ‖⟪W 0, W 1⟫_ℝ • Q (D θ)‖ ≤ ‖D‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hg).trans
      ((hQnorm _).trans (hclm D θ hnθ.le))
  have hR : ‖⟪D (W 1), θ⟫_ℝ • W 0‖ ≤ ‖D‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |⟪D (W 1), θ⟫_ℝ| := mul_le_of_le_one_right (abs_nonneg _) (hWnorm 0)
      _ ≤ ‖D (W 1)‖ * ‖θ‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖D‖ := by rw [hnθ, mul_one]; exact hclm D (W 1) (hWnorm 1)
  change ‖∑ I : Fin 2 → Fin 2, (∏ b : Fin 2, c (I b) b) •
    hmChartJet x (fun y => F y.val) 2 p I‖ ≤ ‖L‖ + 2 * ‖D‖
  rw [hcontract]
  calc
    ‖B (W 0) (W 1)‖ ≤
        (‖Q (L (W 0) (W 1))‖ + ‖⟪W 0, W 1⟫_ℝ • Q (D θ)‖) +
          ‖⟪D (W 1), θ⟫_ℝ • W 0‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (‖L‖ + ‖D‖) + ‖D‖ := add_le_add (add_le_add hH hA) hR
    _ = ‖L‖ + 2 * ‖D‖ := by ring

end

end Schauder
