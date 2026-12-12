import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonHorizontalHolderJets

/-! # Spatial jets of the variation of an implicit intersection

The estimates start from the differentiated equation for the moving intersection. Freezing
the forward Jacobian at the observation point removes the highest derivative of the variation
from the Leibniz remainder. The estimates therefore depend on the forward coefficients and the
zeroth-order inverse bound.
-/

namespace Schauder.Analyticity

open Set Filter
open scoped ContDiff Topology BigOperators

variable {E X Y Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem norm_applyJet_le_sum {n : ℕ} {p : E} {A : E → X →L[ℝ] Y} {v : E → X}
    (hA : ContDiffAt ℝ n A p) (hv : ContDiffAt ℝ n v p) :
    ‖iteratedFDeriv ℝ n (fun x ↦ A x (v x)) p‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i A p‖ *
        ‖iteratedFDeriv ℝ (n - i) v p‖ := by
  obtain ⟨U, hU, ho, hp⟩ := mem_nhds_iff.mp
    ((hA.eventually (by simp)).and (hv.eventually (by simp)))
  have hAU : ContDiffOn ℝ n A U := fun x hx ↦ (hU hx).1.contDiffWithinAt
  have hvU : ContDiffOn ℝ n v U := fun x hx ↦ (hU hx).2.contDiffWithinAt
  simpa only [iteratedFDerivWithin_of_isOpen _ ho hp] using
    norm_iteratedFDerivWithin_clm_apply hAU hvU ho.uniqueDiffOn hp (n := n) le_rfl

private theorem norm_mmap_le_of_coercive {n : ℕ} (L : X →L[ℝ] Y)
    (D : E [×n]→L[ℝ] X) {K : ℝ} (hK : 0 ≤ K) (hL : ∀ w, ‖w‖ ≤ K * ‖L w‖) :
    ‖D‖ ≤ K * ‖L.compContinuousMultilinearMap D‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  calc
    ‖D v‖ ≤ K * ‖L (D v)‖ := hL _
    _ ≤ K * (‖L.compContinuousMultilinearMap D‖ * ∏ i, ‖v i‖) :=
      mul_le_mul_of_nonneg_left ((L.compContinuousMultilinearMap D).le_opNorm v) hK
    _ = _ := (mul_assoc ..).symm

/-- Spatial derivatives of the solution of the differentiated implicit equation. A single
constant works at all observation points and for all right-hand sides. Only the positive-order
jets of the forward coefficient and a lower bound for its value enter the constant. -/
theorem exists_implicitVariation_jetBound (m : ℕ) (K M : ℝ) (hK : 0 ≤ K) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : E → X →L[ℝ] Y} {v : E → X} {b : E → Y} {p : E} {D : ℝ},
      ContDiffAt ℝ m A p → ContDiffAt ℝ m v p → ContDiffAt ℝ m b p →
      (∀ᶠ x in 𝓝 p, A x (v x) = b x) → (∀ w, ‖w‖ ≤ K * ‖A p w‖) →
      (∀ j, 1 ≤ j → j ≤ m → ‖iteratedFDeriv ℝ j A p‖ ≤ M) →
      0 ≤ D → (∀ j ≤ m, ‖iteratedFDeriv ℝ j b p‖ ≤ D) →
      ∀ j ≤ m, ‖iteratedFDeriv ℝ j v p‖ ≤ C * D := by
  induction m with
  | zero =>
    refine ⟨K, hK, ?_⟩
    intro A v b p D _ _ _ he hL _ _ hb j hj
    obtain rfl : j = 0 := by omega
    rw [norm_iteratedFDeriv_zero]
    have he₀ := mem_of_mem_nhds he
    exact (hL _).trans (by rw [he₀]; simpa only [norm_iteratedFDeriv_zero] using
      mul_le_mul_of_nonneg_left (hb 0 le_rfl) hK)
  | succ m ih =>
    obtain ⟨C, hC, hprev⟩ := ih
    let n := m + 1
    let T := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * M * C
    have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ by positivity
    refine ⟨max C (K * (1 + T)), hC.trans (le_max_left ..), ?_⟩
    intro A v b p D hA hv hb he hL hAJ hD hbJ j hj
    have hm : (m : ℕ∞ω) ≤ (n : ℕ) := Nat.cast_le.mpr (Nat.le_succ m)
    have hlow := hprev (hA.of_le hm) (hv.of_le hm) (hb.of_le hm) he hL
      (fun i hi hi' ↦ hAJ i hi (by omega)) hD (fun i hi ↦ hbJ i (by omega))
    by_cases hjm : j ≤ m
    · exact (hlow j hjm).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hD)
    obtain rfl : j = n := by dsimp [n]; omega
    let H : E → X →L[ℝ] Y := (fun _ ↦ A p) - A
    let R := fun x ↦ H x (v x)
    have hH : ContDiffAt ℝ n H p := contDiffAt_const.sub hA
    have hR : ContDiffAt ℝ n R p := hH.clm_apply hv
    have hRJ : ‖iteratedFDeriv ℝ n R p‖ ≤ T * D := by
      apply (norm_applyJet_le_sum hH hv).trans
      unfold T
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hiz : i = 0
      · subst i
        simp only [norm_iteratedFDeriv_zero, H, Pi.sub_apply, sub_self, norm_zero, mul_zero,
          zero_mul]
        positivity
      have hHJi : ‖iteratedFDeriv ℝ i H p‖ ≤ M := by
        rw [show H = (fun _ ↦ A p) - A from rfl,
          iteratedFDeriv_sub_apply contDiffAt_const (hA.of_le (Nat.cast_le.mpr hi')),
          iteratedFDeriv_const_of_ne hiz, Pi.zero_apply, zero_sub, norm_neg]
        exact hAJ i (by omega) hi'
      have hvi := hlow (n - i) (by dsimp [n]; omega)
      calc
        _ ≤ (n.choose i : ℝ) * M * (C * D) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hHJi (by positivity)) hvi (norm_nonneg _)
            (by positivity)
        _ = _ := by ring
    have he' : A p ∘ v =ᶠ[𝓝 p] b + R := by
      filter_upwards [he] with x hx
      change A p (v x) = b x + (A p (v x) - A x (v x))
      rw [hx, add_sub_cancel]
    have hjet := (he'.iteratedFDeriv ℝ n).eq_of_nhds
    rw [(A p).iteratedFDeriv_comp_left hv le_rfl, iteratedFDeriv_add_apply hb hR] at hjet
    calc
      _ ≤ K * ‖(A p).compContinuousMultilinearMap (iteratedFDeriv ℝ n v p)‖ :=
        norm_mmap_le_of_coercive _ _ hK hL
      _ ≤ K * (D + T * D) := by
        rw [hjet]
        exact mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add (hbJ n le_rfl) hRJ)) hK
      _ = (K * (1 + T)) * D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) hD

/-- A uniform bound for a derivative and its successor on a convex set gives the full
two-point Hölder estimate for the first of the two. -/
theorem norm_jet_sub_le_of_succ {S : Set E} {f : E → Y} {i : ℕ} {γ B : ℝ}
    (hS : Convex ℝ S) (hf : ∀ p ∈ S, ContDiffAt ℝ (i + 1 : ℕ) f p)
    (hB : 0 ≤ B) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hjet : ∀ p ∈ S, ‖iteratedFDeriv ℝ i f p‖ ≤ B)
    (hnext : ∀ p ∈ S, ‖iteratedFDeriv ℝ (i + 1) f p‖ ≤ B)
    {p q : E} (hp : p ∈ S) (hq : q ∈ S) :
    ‖iteratedFDeriv ℝ i f p - iteratedFDeriv ℝ i f q‖ ≤ 2 * B * dist p q ^ γ := by
  by_cases hd : dist p q ≤ 1
  · have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun x hx ↦ (hf x hx).differentiableAt_iteratedFDeriv (m := i) (Nat.cast_lt.mpr (Nat.lt_succ_self i)))
      (fun x hx ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hnext x hx) hS hq hp
    rw [← dist_eq_norm p q] at hlip
    have hdγ : dist p q ≤ dist p q ^ γ := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' (dist_nonneg (x := p) (y := q)) hd hγ hγ₁
    exact hlip.trans (mul_le_mul (by linarith) hdγ dist_nonneg (by positivity))
  · have hone := Real.one_le_rpow (le_of_not_ge hd) hγ
    exact (norm_sub_le ..).trans ((add_le_add (hjet p hp) (hjet q hq)).trans
      (by linarith only [mul_le_mul_of_nonneg_left hone (show 0 ≤ 2 * B by positivity)]))

/-- On a convex domain the highest Hölder seminorm and the derivative suprema control the
same Hölder seminorm at every lower order, independently of the domain diameter. -/
theorem HorizontalHolderBound.jet_sub_le {S : Set E} {f : E → Y} {m : ℕ} {γ B : ℝ}
    (h : HorizontalHolderBound S f m γ B) (hS : Convex ℝ S)
    (hf : ∀ p ∈ S, ContDiffAt ℝ m f p) (hB : 0 ≤ B) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {i : ℕ} (hi : i ≤ m) {p q : E} (hp : p ∈ S) (hq : q ∈ S) :
    ‖iteratedFDeriv ℝ i f p - iteratedFDeriv ℝ i f q‖ ≤ 2 * B * dist p q ^ γ := by
  rcases hi.eq_or_lt with rfl | hi
  · exact (h.2 p hp q hq).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  exact norm_jet_sub_le_of_succ hS (fun x hx ↦ (hf x hx).of_le (Nat.cast_le.mpr hi)) hB hγ hγ₁
    (h.1 i hi.le) (h.1 (i + 1) hi) hp hq

private theorem norm_applyJet_le {m i : ℕ} (hi : i ≤ m) {p : E} {A : E → X →L[ℝ] Y}
    {v : E → X} (hA : ContDiffAt ℝ m A p) (hv : ContDiffAt ℝ m v p)
    {B D : ℝ} (hB : 0 ≤ B)
    (hAJ : ∀ j ≤ m, ‖iteratedFDeriv ℝ j A p‖ ≤ B)
    (hvJ : ∀ j ≤ m, ‖iteratedFDeriv ℝ j v p‖ ≤ D) :
    ‖iteratedFDeriv ℝ i (fun x ↦ A x (v x)) p‖ ≤ 2 ^ m * B * D := by
  have hi' : (i : ℕ∞ω) ≤ m := Nat.cast_le.mpr hi
  apply (norm_applyJet_le_sum (hA.of_le hi') (hv.of_le hi')).trans
  calc
    _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (B * D) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hAJ j (by
        have := Finset.mem_range.mp hj
        omega)) (by positivity)) (hvJ _ ((Nat.sub_le ..).trans hi)) (norm_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ i * (B * D) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := by
      rw [mul_assoc]
      have hD := (norm_nonneg _).trans (hvJ 0 (Nat.zero_le _))
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (mul_nonneg hB hD)

private theorem translated_contDiffAt {m : ℕ} {f : E → Y} {p : E}
    (hf : ContDiffAt ℝ m f p) : ContDiffAt ℝ m (fun x ↦ f (x + p)) 0 := by
  have h : ContDiffAt ℝ m f (0 + p) := by simpa only [zero_add] using hf
  exact h.comp 0 (contDiffAt_id.add contDiffAt_const)

private theorem translated_jet {f : E → Y} (i : ℕ) (p : E) :
    iteratedFDeriv ℝ i (fun x ↦ f (x + p)) 0 = iteratedFDeriv ℝ i f p := by
  rw [iteratedFDeriv_comp_add_right, zero_add]

/-- Sharp two-point Hölder estimate for the differentiated implicit equation on a convex
chart. Both the coefficient and the forcing are used only through order `m`, including the
two-point seminorm of that last derivative. The estimate is linear in the forcing norm. -/
theorem exists_implicitVariation_holderBound (m : ℕ) (K M : ℝ) (hK : 0 ≤ K) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : Set E} {A : E → X →L[ℝ] Y} {v : E → X} {b : E → Y}
      {γ D : ℝ}, Convex ℝ S → 0 ≤ γ → γ ≤ 1 → 0 ≤ D →
      (∀ p ∈ S, ContDiffAt ℝ m A p) → (∀ p ∈ S, ContDiffAt ℝ m v p) →
      (∀ p ∈ S, ContDiffAt ℝ m b p) → (∀ p ∈ S, ∀ᶠ x in 𝓝 p, A x (v x) = b x) →
      (∀ p ∈ S, ∀ w, ‖w‖ ≤ K * ‖A p w‖) → HorizontalHolderBound S A m γ M →
      HorizontalHolderBound S b m γ D → HorizontalHolderBound S v m γ (C * D) := by
  obtain ⟨C, hC, hsolve⟩ := exists_implicitVariation_jetBound (E := E) (X := X) (Y := Y) m K M hK hM
  let T : ℝ := 2 + 2 ^ m * (2 * M) * C
  have hT : 0 ≤ T := by dsimp [T]; positivity
  refine ⟨max C (C * T), hC.trans (le_max_left ..), ?_⟩
  intro S A v b γ D hS hγ hγ₁ hD hA hv hb he hL hAJ hbJ
  have hVJ (p : E) (hp : p ∈ S) := hsolve (hA p hp) (hv p hp) (hb p hp) (he p hp)
    (hL p hp) (fun i _ hi ↦ hAJ.1 i hi p hp) hD (fun i hi ↦ hbJ.1 i hi p hp)
  refine ⟨fun i hi p hp ↦ (hVJ p hp i hi).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) hD), ?_⟩
  intro p hp q hq
  let s := dist p q ^ γ
  have hs : 0 ≤ s := Real.rpow_nonneg dist_nonneg _
  let Ap := fun x ↦ A (x + p)
  let Aq := fun x ↦ A (x + q)
  let vp := fun x ↦ v (x + p)
  let vq := fun x ↦ v (x + q)
  let bp := fun x ↦ b (x + p)
  let bq := fun x ↦ b (x + q)
  let R := fun x ↦ (Aq x - Ap x) (vq x)
  have hAp : ContDiffAt ℝ m Ap 0 := translated_contDiffAt (hA p hp)
  have hAq : ContDiffAt ℝ m Aq 0 := translated_contDiffAt (hA q hq)
  have hvp : ContDiffAt ℝ m vp 0 := translated_contDiffAt (hv p hp)
  have hvq : ContDiffAt ℝ m vq 0 := translated_contDiffAt (hv q hq)
  have hbp : ContDiffAt ℝ m bp 0 := translated_contDiffAt (hb p hp)
  have hbq : ContDiffAt ℝ m bq 0 := translated_contDiffAt (hb q hq)
  have hR : ContDiffAt ℝ m R 0 := (hAq.sub hAp).clm_apply hvq
  have hRj (j : ℕ) (hj : j ≤ m) : ‖iteratedFDeriv ℝ j R 0‖ ≤ 2 ^ m * (2 * M * s) * (C * D) := by
    apply norm_applyJet_le hj (hAq.sub hAp) hvq (by positivity)
    · intro i hi
      change ‖iteratedFDeriv ℝ i (Aq - Ap) 0‖ ≤ _
      rw [iteratedFDeriv_sub_apply (hAq.of_le (Nat.cast_le.mpr hi)) (hAp.of_le (Nat.cast_le.mpr hi))]
      simpa only [Aq, Ap, translated_jet, dist_comm q p, s] using
        hAJ.jet_sub_le hS hA hM hγ hγ₁ hi hq hp
    · intro i hi
      simpa only [vq, translated_jet] using hVJ q hq i hi
  have he' : ∀ᶠ x in 𝓝 (0 : E), Ap x ((vp - vq) x) = (bp - bq + R) x := by
    have ht (a : E) : Tendsto (fun x : E ↦ x + a) (𝓝 0) (𝓝 a) := by
      have ht : ContinuousAt (fun x : E ↦ x + a) 0 := continuousAt_id.add continuousAt_const
      simpa only [zero_add] using ht.tendsto
    filter_upwards [(ht p).eventually (he p hp), (ht q).eventually (he q hq)] with x ep eq
    change Ap x (vp x - vq x) = bp x - bq x + (Aq x (vq x) - Ap x (vq x))
    change Ap x (vp x) = bp x at ep
    change Aq x (vq x) = bq x at eq
    rw [map_sub, ep, eq]
    abel
  have hdiff := hsolve hAp (hvp.sub hvq) ((hbp.sub hbq).add hR) he'
    (by simpa only [Ap, zero_add] using hL p hp)
    (fun i _ hi ↦ by simpa only [Ap, translated_jet] using hAJ.1 i hi p hp)
    (show 0 ≤ T * D * s by positivity) (fun j hj ↦ by
      have hj' : (j : ℕ∞ω) ≤ m := Nat.cast_le.mpr hj
      change ‖iteratedFDeriv ℝ j (bp - bq + R) 0‖ ≤ _
      rw [iteratedFDeriv_add_apply (f := bp - bq) ((hbp.sub hbq).of_le hj') (hR.of_le hj'),
        iteratedFDeriv_sub_apply (hbp.of_le hj') (hbq.of_le hj')]
      apply (norm_add_le ..).trans
      have hd := hbJ.jet_sub_le hS hb hD hγ hγ₁ hj hp hq
      simp only [bp, bq, translated_jet]
      exact (add_le_add hd (hRj j hj)).trans_eq (by dsimp [T, s]; ring)) m le_rfl
  change ‖iteratedFDeriv ℝ m (vp - vq) 0‖ ≤ _ at hdiff
  rw [iteratedFDeriv_sub_apply hvp hvq] at hdiff
  simp only [vp, vq, translated_jet] at hdiff
  calc
    _ ≤ C * (T * D * s) := hdiff
    _ = (C * T) * D * s := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hD) hs

end Schauder.Analyticity
