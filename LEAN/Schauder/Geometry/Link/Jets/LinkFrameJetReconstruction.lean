import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

namespace Schauder

open scoped BigOperators InnerProductSpace

theorem LinkAtlas.linkChartJet_eq_sum_linkFrameJet
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (i : Fin A.count) (p : Vec l) (hp : p ∈ (A.param i).source)
    (u : NormalSection Γ) (j : ℕ) (I : Fin j → Fin l) :
    linkChartJet (A.param i) u j p I =
      ∑ a : Fin j → Fin d,
        (∏ b : Fin j, ⟪linkChartVector (A.param i) (I b) p,
          (EuclideanSpace.single (a b) 1 : Vec d)⟫_ℝ) •
          linkFrameJet (A.param i) u j a p := by
  classical
  let x : Vec l → Γ := A.param i
  let g := linkChartMetric x p
  let X (v : Fin l) := linkChartVector x v p
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let C (v : Fin l) (a : Fin d) := ⟪X v, (EuclideanSpace.single a 1 : Vec d)⟫_ℝ
  have hGram (v w : Fin l) : ∑ a : Fin d, C v a * C w a = g w v := by
    calc
      _ = ∑ a : Fin d, ⟪X w, e a⟫_ℝ * ⟪e a, X v⟫_ℝ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [C, e, EuclideanSpace.basisFun_apply]
        rw [real_inner_comm (EuclideanSpace.single a 1 : Vec d) (X v)]
        exact mul_comm _ _
      _ = g w v := e.sum_inner_mul_inner (X w) (X v)
  have hcancel : g⁻¹ * g = 1 :=
    Matrix.nonsing_inv_mul g (ne_of_gt (A.posDef_chartMetric hp).det_pos).isUnit
  have hslot (c v : Fin l) :
      ∑ a : Fin d, C v a * projectedChartCoeff x p c a =
        if c = v then 1 else 0 := by
    calc
      _ = ∑ a : Fin d, ∑ w : Fin l, g⁻¹ c w * (C v a * C w a) := by
        change (∑ a : Fin d, C v a * ∑ w : Fin l, g⁻¹ c w * C w a) = _
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        exact Finset.sum_congr rfl fun w _ => mul_left_comm _ _ _
      _ = ∑ w : Fin l, ∑ a : Fin d, g⁻¹ c w * (C v a * C w a) := Finset.sum_comm
      _ = (g⁻¹ * g) c v := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← Finset.mul_sum, hGram]
      _ = _ := by rw [hcancel, Matrix.one_apply]
  let Q (a : Fin j → Fin d) := ∏ b : Fin j, C (I b) (a b)
  let P (J : Fin j → Fin l) (a : Fin j → Fin d) :=
    ∏ b : Fin j, projectedChartCoeff x p (J b) (a b)
  have hfactor (J : Fin j → Fin l) :
      ∑ a : Fin j → Fin d, Q a * P J a =
        ∏ b : Fin j, (if J b = I b then (1 : ℝ) else 0) := by
    have hprod := Fintype.prod_sum fun (b : Fin j) (a : Fin d) =>
      C (I b) a * projectedChartCoeff x p (J b) a
    simp only [Q, P, ← Finset.prod_mul_distrib]
    rw [← hprod]
    exact Finset.prod_congr rfl fun b _ => hslot (J b) (I b)
  have hdelta (J : Fin j → Fin l) :
      (∏ b : Fin j, (if J b = I b then (1 : ℝ) else 0)) =
        if J = I then 1 else 0 := by
    by_cases h : J = I
    · subst J
      simp
    · have hne : ∃ b : Fin j, J b ≠ I b := by
        by_contra! heq
        exact h (funext heq)
      obtain ⟨b, hb⟩ := hne
      rw [if_neg h]
      exact Finset.prod_eq_zero (Finset.mem_univ b) (if_neg hb)
  let V (J : Fin j → Fin l) := linkChartJet x u j p J
  change V I = ∑ a : Fin j → Fin d, Q a • (∑ J : Fin j → Fin l, P J a • V J)
  symm
  calc
    _ = ∑ a : Fin j → Fin d, ∑ J : Fin j → Fin l, (Q a * P J a) • V J := by
      simp only [Finset.smul_sum, smul_smul]
    _ = ∑ J : Fin j → Fin l, (∑ a : Fin j → Fin d, Q a * P J a) • V J := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_smul]
    _ = ∑ J : Fin j → Fin l, (if J = I then (1 : ℝ) else 0) • V J := by
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [hfactor, hdelta]
    _ = (if I = I then (1 : ℝ) else 0) • V I := by
      refine Finset.sum_eq_single_of_mem
        (f := fun J : Fin j → Fin l => (if J = I then (1 : ℝ) else 0) • V J)
        I (Finset.mem_univ I) ?_
      intro J _ hJI
      rw [if_neg hJI, zero_smul]
    _ = V I := by rw [if_pos rfl, one_smul]

end Schauder
