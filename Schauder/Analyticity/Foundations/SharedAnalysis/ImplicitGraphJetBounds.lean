import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno

/-! # Quantitative higher derivatives of implicit graphs -/

namespace Schauder.Analyticity

open Set Metric Filter
open scoped ContDiff Topology BigOperators

noncomputable section

variable {E X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem iteratedFDeriv_linear_of_two_le (L : E →L[ℝ] Y) (x : E) {k : ℕ} (hk : 2 ≤ k) :
    iteratedFDeriv ℝ k L x = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 + 1 := ⟨k - 2, by omega⟩
  ext v
  simp [iteratedFDeriv_succ_apply_right, L.fderiv, iteratedFDeriv_succ_const]

private theorem partSize_lt_of_two_le {m : ℕ} (c : OrderedFinpartition m)
    (hc : 2 ≤ c.length) (i : Fin c.length) : c.partSize i < m := by
  let : Nontrivial (Fin c.length) := Fin.nontrivial_iff_two_le.mpr hc
  obtain ⟨j, hj⟩ := exists_ne i
  have hs : ∑ t, c.partSize t = m := by
    simpa using c.sum_sigma_eq_sum (fun _ ↦ (1 : ℕ))
  apply lt_of_lt_of_eq _ hs
  exact Finset.single_lt_sum hj (Finset.mem_univ i) (Finset.mem_univ j) (c.partSize_pos j)
    fun _ _ _ ↦ Nat.zero_le _

private theorem norm_compJet_of_vanishing_fderiv {H : X → Y} {V : E → X} {p : E}
    {m : ℕ} (hm : 2 ≤ m) (hH : ContDiffAt ℝ m H (V p)) (hV : ContDiffAt ℝ m V p)
    (hD : fderiv ℝ H (V p) = 0) (M : ℕ → ℝ) {B : ℝ}
    (hM : ∀ j, 2 ≤ j → j ≤ m → ‖iteratedFDeriv ℝ j H (V p)‖ ≤ M j)
    (hB : ∀ j, 1 ≤ j → j < m → ‖iteratedFDeriv ℝ j V p‖ ≤ B) :
    ‖iteratedFDeriv ℝ m (H ∘ V) p‖ ≤
      ∑ c : OrderedFinpartition m, |M c.length| * |B| ^ c.length := by
  classical
  rw [iteratedFDeriv_comp hH hV (by simp), FormalMultilinearSeries.taylorComp]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro c _
  apply (c.norm_compAlongOrderedFinpartition_le _ _).trans
  change ‖iteratedFDeriv ℝ c.length H (V p)‖ * (∏ i, ‖iteratedFDeriv ℝ (c.partSize i) V p‖) ≤ _
  by_cases hc : c.length = 1
  · have hz : ‖iteratedFDeriv ℝ c.length H (V p)‖ = 0 := by
      rw [hc, norm_iteratedFDeriv_one, hD, norm_zero]
    rw [hz, zero_mul]
    positivity
  · have hlen := c.length_pos (by omega)
    have h₂ : 2 ≤ c.length := by omega
    have hprod : (∏ i, ‖iteratedFDeriv ℝ (c.partSize i) V p‖) ≤ ∏ _ : Fin c.length, |B| :=
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
        (hB _ (c.partSize_pos i) (partSize_lt_of_two_le c h₂ i)).trans (le_abs_self _)
    exact mul_le_mul ((hM _ h₂ c.length_le).trans (le_abs_self _)) (by simpa using hprod)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (abs_nonneg _)

/-- Finite-order derivative bounds for a lift through a map with a bounded-below
differential. The target of the composition is a fixed linear map. -/
theorem exists_linearLift_jetBound_finite (m : ℕ) (M : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : X → Y) (V : E → X) (J : E →L[ℝ] Y) (p : E), ‖J‖ ≤ 1 →
      ContDiffAt ℝ m F (V p) → ContDiffAt ℝ m V p → F ∘ V =ᶠ[𝓝 p] J →
      (∀ w, ‖w‖ ≤ K * ‖fderiv ℝ F (V p) w‖) →
      (∀ k, 2 ≤ k → k ≤ m → ‖iteratedFDeriv ℝ k F (V p)‖ ≤ M k) →
      ∀ k, 1 ≤ k → k ≤ m → ‖iteratedFDeriv ℝ k V p‖ ≤ B := by
  classical
  induction m with
  | zero => exact ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ _ _ k hk hk' ↦ by omega⟩
  | succ m ih =>
    obtain ⟨B, hB, hprev⟩ := ih
    let T := ∑ c : OrderedFinpartition (m + 1), |M c.length| * |B| ^ c.length
    have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ by positivity
    refine ⟨max (max B K) (K * T), hB.trans ((le_max_left ..).trans (le_max_left ..)), ?_⟩
    intro F V J p hJ hF hV hInv hlower hM k hk hkm
    have hm : (m : ℕ∞ω) ≤ (m + 1 : ℕ) := Nat.cast_le.mpr (Nat.le_succ _)
    have hprev' := hprev F V J p hJ (hF.of_le hm) (hV.of_le hm) hInv hlower
      (fun j hj hj' ↦ hM j hj (by omega))
    by_cases hsmall : k ≤ m
    · exact (hprev' k hk hsmall).trans ((le_max_left ..).trans (le_max_left ..))
    obtain rfl : k = m + 1 := by omega
    set L := fderiv ℝ F (V p)
    by_cases hm : m + 1 = 1
    · rw [hm, norm_iteratedFDeriv_one]
      apply le_trans _ ((le_max_right B K).trans (le_max_left ..))
      apply ContinuousLinearMap.opNorm_le_bound _ hK
      intro w
      have hd := hInv.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp p (hF.differentiableAt (by simp)) (hV.differentiableAt (by simp)), J.fderiv] at hd
      change L.comp (fderiv ℝ V p) = _ at hd
      have hh := hlower (fderiv ℝ V p w)
      change ‖fderiv ℝ V p w‖ ≤ K * ‖L.comp (fderiv ℝ V p) w‖ at hh
      rw [hd] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left ((J.le_opNorm w).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hJ (norm_nonneg w))) hK)
    have hm' : 2 ≤ m + 1 := by omega
    let H := F - (L : X → Y)
    have hH : ContDiffAt ℝ (m + 1 : ℕ) H (V p) := hF.sub L.contDiff.contDiffAt
    have hD : fderiv ℝ H (V p) = 0 := by
      rw [show H = F - (L : X → Y) from rfl, fderiv_sub (hF.differentiableAt (by simp))
        L.differentiableAt, L.fderiv, ← show fderiv ℝ F (V p) = L from rfl, sub_self]
    have hrest : ‖iteratedFDeriv ℝ (m + 1) (H ∘ V) p‖ ≤ T :=
      norm_compJet_of_vanishing_fderiv hm' hH hV hD M (fun j hj hj' ↦ by
        rw [show H = F - (L : X → Y) from rfl, iteratedFDeriv_sub_apply (hF.of_le (Nat.cast_le.mpr hj'))
          L.contDiff.contDiffAt, iteratedFDeriv_linear_of_two_le L _ hj, sub_zero]
        exact hM j hj hj') (fun j hj hj' ↦ hprev' j hj (by omega))
    have he : H ∘ V =ᶠ[𝓝 p] (J : E → Y) - ((L : X → Y) ∘ V) := by
      filter_upwards [hInv] with y hy using congrArg (· - L (V y)) hy
    have hjet := (he.iteratedFDeriv ℝ (m + 1)).eq_of_nhds
    rw [iteratedFDeriv_sub_apply J.contDiff.contDiffAt (L.contDiff.contDiffAt.comp p hV),
      show iteratedFDeriv ℝ (m + 1) J p = 0 from
        iteratedFDeriv_linear_of_two_le J p hm',
      zero_sub, L.iteratedFDeriv_comp_left hV (by simp)] at hjet
    rw [hjet, norm_neg] at hrest
    apply le_trans _ (le_max_right ..)
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro v
    have hpoint := (L.compContinuousMultilinearMap (iteratedFDeriv ℝ (m + 1) V p)).le_opNorm v
    calc
      _ ≤ K * ‖L (iteratedFDeriv ℝ (m + 1) V p v)‖ := hlower _
      _ ≤ K * (T * ∏ i, ‖v i‖) := by
        apply mul_le_mul_of_nonneg_left _ hK
        exact hpoint.trans (mul_le_mul_of_nonneg_right hrest (by positivity))
      _ = _ := (mul_assoc ..).symm

/-- Higher derivatives of a local implicit graph are controlled by derivatives of its
defining equation and a lower bound for its partial differential in the unknown.
All constants precede the local solution. -/
theorem exists_implicitGraph_jetBound_finite (m : ℕ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : E × X → Y) (g : E → X) (p : E),
      ContDiffAt ℝ m F (p, g p) → ContDiffAt ℝ m g p →
      (∀ᶠ q in 𝓝 p, F (q, g q) = 0) →
      ‖fderiv ℝ F (p, g p)‖ ≤ M →
      (∀ w, ‖w‖ ≤ K * ‖fderiv ℝ F (p, g p) (0,w)‖) →
      (∀ j, 2 ≤ j → j ≤ m → ‖iteratedFDeriv ℝ j F (p, g p)‖ ≤ M) →
      ∀ j, 1 ≤ j → j ≤ m → ‖iteratedFDeriv ℝ j g p‖ ≤ B := by
  by_cases hm : m = 0
  · subst m
    exact ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ _ j hj hj' ↦ by omega⟩
  let C := max 1 (K * (1+M))
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  obtain ⟨B, hB, hlift⟩ := exists_linearLift_jetBound_finite (E := E) (X := E × X) (Y := E × Y)
    m (fun _ => M) C hC
  refine ⟨B, hB, ?_⟩
  intro F g p hF hg hzero hDF hlower hjets
  let V (q : E) := (q, g q)
  let H (q : E × X) := (q.1, F q)
  let D := fderiv ℝ F (p, g p)
  let D' := (ContinuousLinearMap.fst ℝ E X).prod D
  have hH : ContDiffAt ℝ m H (V p) := contDiffAt_fst.prodMk hF
  have hV : ContDiffAt ℝ m V p := contDiffAt_id.prodMk hg
  have hHD : fderiv ℝ H (V p) = D' :=
    (hasFDerivAt_fst.prodMk (hF.differentiableAt (by exact_mod_cast hm)).hasFDerivAt).fderiv
  have hl (q : E × X) : ‖q‖ ≤ C * ‖D' q‖ := by
    have ha : ‖q.1‖ ≤ ‖D' q‖ := norm_fst_le (D' q)
    have hd : ‖D q‖ ≤ ‖D' q‖ := norm_snd_le (D' q)
    have heq : D (0, q.2) = D q - D (q.1, 0) := by
      rw [← map_sub]
      congr 1
      ext <;> simp
    have he : ‖D (q.1, 0)‖ ≤ M * ‖D' q‖ := by
      refine (D.le_opNorm _).trans ?_
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      exact mul_le_mul hDF ha (norm_nonneg _) hM
    have hz := hlower q.2
    change ‖q.2‖ ≤ K * ‖D (0, q.2)‖ at hz
    rw [heq] at hz
    rw [Prod.norm_def, max_le_iff]
    refine ⟨ha.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)), ?_⟩
    calc
      _ ≤ K * (‖D q‖ + ‖D (q.1, 0)‖) :=
        hz.trans (mul_le_mul_of_nonneg_left (norm_sub_le ..) hK)
      _ ≤ K * (‖D' q‖ + M * ‖D' q‖) := mul_le_mul_of_nonneg_left (add_le_add hd he) hK
      _ = (K * (1+M)) * ‖D' q‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have hcomp : H ∘ V =ᶠ[𝓝 p] (ContinuousLinearMap.inl ℝ E Y : E → E × Y) := by
    filter_upwards [hzero] with q hq
    exact Prod.ext rfl hq
  have hHi (j : ℕ) (hj : 2 ≤ j) (hjm : j ≤ m) : ‖iteratedFDeriv ℝ j H (V p)‖ ≤ M := by
    rw [show H = fun z => (z.1, F z) from rfl, iteratedFDeriv_prodMk contDiffAt_fst hF (Nat.cast_le.mpr hjm),
      ContinuousMultilinearMap.opNorm_prod]
    change max ‖iteratedFDeriv ℝ j (ContinuousLinearMap.fst ℝ E X) (V p)‖ _ ≤ _
    rw [iteratedFDeriv_linear_of_two_le _ _ hj, norm_zero]
    exact max_le hM (hjets j hj hjm)
  have h := hlift H V (ContinuousLinearMap.inl ℝ E Y) p
    (ContinuousLinearMap.norm_inl_le_one ℝ E Y) hH hV hcomp (fun q => hHD ▸ hl q) hHi
  intro j hj hjm
  have h' := h j hj hjm
  rw [show V = fun x => (id x, g x) from rfl, iteratedFDeriv_prodMk contDiffAt_id hg (Nat.cast_le.mpr hjm),
    ContinuousMultilinearMap.opNorm_prod] at h'
  exact (le_max_right _ _).trans h'

/-- Smooth specialization of the finite-order lift bound. -/
theorem exists_linearLift_jetBound (m : ℕ) (M : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : X → Y) (V : E → X) (J : E →L[ℝ] Y) (p : E), ‖J‖ ≤ 1 →
      ContDiffAt ℝ ∞ F (V p) → ContDiffAt ℝ ∞ V p → F ∘ V =ᶠ[𝓝 p] J →
      (∀ w, ‖w‖ ≤ K * ‖fderiv ℝ F (V p) w‖) →
      (∀ k, 2 ≤ k → k ≤ m → ‖iteratedFDeriv ℝ k F (V p)‖ ≤ M k) →
      ∀ k, 1 ≤ k → k ≤ m → ‖iteratedFDeriv ℝ k V p‖ ≤ B := by
  obtain ⟨B, hB, h⟩ := exists_linearLift_jetBound_finite (E := E) (X := X) (Y := Y) m M K hK
  exact ⟨B, hB, fun F V J p hJ hF hV ↦ h F V J p hJ (hF.of_le (by simp)) (hV.of_le (by simp))⟩

/-- Smooth specialization of the finite-order implicit graph bound. -/
theorem exists_implicitGraph_jetBound (m : ℕ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : E × X → Y) (g : E → X) (p : E),
      ContDiffAt ℝ ∞ F (p, g p) → ContDiffAt ℝ ∞ g p →
      (∀ᶠ q in 𝓝 p, F (q, g q) = 0) →
      ‖fderiv ℝ F (p, g p)‖ ≤ M →
      (∀ w, ‖w‖ ≤ K * ‖fderiv ℝ F (p, g p) (0,w)‖) →
      (∀ j, 2 ≤ j → j ≤ m → ‖iteratedFDeriv ℝ j F (p, g p)‖ ≤ M) →
      ∀ j, 1 ≤ j → j ≤ m → ‖iteratedFDeriv ℝ j g p‖ ≤ B := by
  obtain ⟨B, hB, h⟩ := exists_implicitGraph_jetBound_finite (E := E) (X := X) (Y := Y) m M K hM hK
  exact ⟨B, hB, fun F g p hF hg ↦ h F g p (hF.of_le (by simp)) (hg.of_le (by simp))⟩

end

end Schauder.Analyticity
