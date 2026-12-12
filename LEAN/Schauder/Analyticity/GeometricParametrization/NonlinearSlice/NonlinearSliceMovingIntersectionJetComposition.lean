import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionJets

/-! # Hölder jets at the moving point of an implicit intersection

Faà di Bruno's formula transfers the prescribed Hölder exponent in the forward residual to its
Jacobian along the implicit graph. Applying the differentiated equation then bounds the spatial
Hölder norm of the velocity linearly in the horizontal perturbation.
-/

namespace Schauder.Analyticity

open Set Filter
open scoped ContDiff Topology BigOperators

variable {E X Y Z W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The full differential has the Hölder bound one order lower, with the same constant. -/
theorem HorizontalHolderBound.fderiv {U : Set X} {f : X → Y} {m : ℕ} {γ M : ℝ}
    (h : HorizontalHolderBound U f (m + 1) γ M) :
    HorizontalHolderBound U (fderiv ℝ f) m γ M := by
  refine ⟨fun j hj x hx ↦ ?_, fun p hp q hq ↦ ?_⟩
  · rw [norm_iteratedFDeriv_fderiv]
    exact h.1 (j + 1) (by omega) x hx
  · simpa only [← dist_eq_norm, iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
      LinearIsometryEquiv.dist_map] using h.2 p hp q hq

/-- Applying a fixed linear map multiplies the Hölder bound by its operator norm. -/
theorem HorizontalHolderBound.linear_comp {U : Set X} {f : X → Y} {m : ℕ} {γ M : ℝ}
    (h : HorizontalHolderBound U f m γ M) (hf : ∀ p ∈ U, ContDiffAt ℝ m f p) (L : Y →L[ℝ] Z) :
    HorizontalHolderBound U (L ∘ f) m γ (‖L‖ * M) := by
  refine ⟨fun j hj x hx ↦ (L.norm_iteratedFDeriv_comp_left (hf x hx) (Nat.cast_le.mpr hj)).trans
    (mul_le_mul_of_nonneg_left (h.1 j hj x hx) (norm_nonneg _)), fun p hp q hq ↦ ?_⟩
  rw [L.iteratedFDeriv_comp_left (hf p hp) le_rfl, L.iteratedFDeriv_comp_left (hf q hq) le_rfl]
  let P := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin m ↦ X) Y Z L
  change ‖P (iteratedFDeriv ℝ m f p) - P (iteratedFDeriv ℝ m f q)‖ ≤ _
  rw [← map_sub]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    ((mul_le_mul_of_nonneg_left (h.2 p hp q hq) (norm_nonneg _)).trans_eq (mul_assoc ..).symm)

/-- A change of observation point with bounded positive derivatives through order `m+1`
preserves a finite `C^{m,γ}` bound, linearly in the outer function's norm. The Hölder
seminorm of its top derivative is used at the two image points. -/
theorem exists_composition_holderBound (m : ℕ) (D : ℝ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : Set E} {U : Set X} {g : X → Y} {f : E → X} {M γ : ℝ},
      Convex ℝ S → Convex ℝ U → MapsTo f S U → 0 ≤ M → 0 ≤ γ → γ ≤ 1 →
      (∀ p ∈ U, ContDiffAt ℝ m g p) → (∀ p ∈ S, ContDiffAt ℝ (m + 1 : ℕ) f p) →
      (∀ j, 1 ≤ j → j ≤ m + 1 → ∀ p ∈ S, ‖iteratedFDeriv ℝ j f p‖ ≤ D) →
      HorizontalHolderBound U g m γ M → HorizontalHolderBound S (g ∘ f) m γ (C * M) := by
  classical
  let V (j : ℕ) := ∑ c : OrderedFinpartition j, D ^ c.length
  let T := ∑ c : OrderedFinpartition m,
    ((c.length : ℝ) * D ^ (c.length - 1) * (2 * D) + 2 * D * D ^ c.length)
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hV (j : ℕ) : 0 ≤ V j := Finset.sum_nonneg fun _ _ ↦ pow_nonneg hD₀ _
  let B := ∑ j ∈ Finset.range (m + 1), V j
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ hV j
  refine ⟨max B T, hB.trans (le_max_left ..), ?_⟩
  intro S U g f M γ hS hU hmap hM hγ hγ₁ hg hf hfJ hgJ
  have hfm (p : E) (hp : p ∈ S) : ContDiffAt ℝ m f p := (hf p hp).of_le (Nat.cast_le.mpr (by omega))
  have hprod {j : ℕ} (c : OrderedFinpartition j) (hj : j ≤ m) (x : E) (hx : x ∈ S) :
      ∏ i, ‖iteratedFDeriv ℝ (c.partSize i) f x‖ ≤ D ^ c.length := by
    calc
      _ ≤ ∏ _ : Fin c.length, D := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
        hfJ _ (c.partSize_pos i) ((c.partSize_le i).trans (by omega)) x hx
      _ = _ := by simp
  refine ⟨?_, ?_⟩
  · intro j hj p hp
    rw [iteratedFDeriv_comp (hg _ (hmap hp)) (hfm p hp) (Nat.cast_le.mpr hj),
      FormalMultilinearSeries.taylorComp]
    apply (norm_sum_le _ _).trans
    have hVj : V j ≤ B := Finset.single_le_sum (fun k _ ↦ hV k) (Finset.mem_range.mpr (by omega))
    calc
      _ ≤ ∑ c : OrderedFinpartition j, D ^ c.length * M := by
        apply Finset.sum_le_sum
        intro c _
        apply (c.norm_compAlongOrderedFinpartition_le _ _).trans
        change ‖iteratedFDeriv ℝ c.length g (f p)‖ * _ ≤ _
        rw [mul_comm (D ^ c.length)]
        exact mul_le_mul (hgJ.1 _ (c.length_le.trans hj) _ (hmap hp)) (hprod c hj p hp)
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hM
      _ = V j * M := Finset.sum_mul .. |>.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hVj.trans (le_max_left ..)) hM
  · intro p hp q hq
    let s := dist p q ^ γ
    have hs : 0 ≤ s := Real.rpow_nonneg dist_nonneg _
    have hlip : dist (f p) (f q) ≤ D * dist p q := by
      rw [dist_eq_norm, dist_eq_norm]
      apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) _ _ hS hq hp
      · exact fun x hx ↦ (hf x hx).differentiableAt (by simp)
      · intro x hx
        simpa only [norm_iteratedFDeriv_one] using hfJ 1 le_rfl (by omega) x hx
    have himage : dist (f p) (f q) ^ γ ≤ D * s := by
      calc
        _ ≤ (D * dist p q) ^ γ := Real.rpow_le_rpow dist_nonneg hlip hγ
        _ = D ^ γ * s := Real.mul_rpow hD₀ dist_nonneg
        _ ≤ D * s := mul_le_mul_of_nonneg_right (by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hD hγ₁) hs
    rw [iteratedFDeriv_comp (hg _ (hmap hp)) (hfm p hp) le_rfl,
      iteratedFDeriv_comp (hg _ (hmap hq)) (hfm q hq) le_rfl,
      FormalMultilinearSeries.taylorComp, FormalMultilinearSeries.taylorComp,
      ← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ c : OrderedFinpartition m, ((c.length : ℝ) * D ^ (c.length - 1) * (2 * D) +
            2 * D * D ^ c.length) * (M * s) := by
        apply Finset.sum_le_sum
        intro c _
        let a := fun i ↦ iteratedFDeriv ℝ (c.partSize i) f p
        let b := fun i ↦ iteratedFDeriv ℝ (c.partSize i) f q
        have ha : ‖a‖ ≤ D := (pi_norm_le_iff_of_nonneg hD₀).2 fun i ↦
          hfJ _ (c.partSize_pos i) ((c.partSize_le i).trans (by omega)) p hp
        have hb : ‖b‖ ≤ D := (pi_norm_le_iff_of_nonneg hD₀).2 fun i ↦
          hfJ _ (c.partSize_pos i) ((c.partSize_le i).trans (by omega)) q hq
        have hab : ‖a - b‖ ≤ 2 * D * s := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
          norm_jet_sub_le_of_succ hS (fun x hx ↦ (hf x hx).of_le
            (Nat.cast_le.mpr (Nat.succ_le_succ (c.partSize_le i)))) hD₀ hγ hγ₁
            (hfJ _ (c.partSize_pos i) ((c.partSize_le i).trans (by omega)))
            (hfJ _ (by omega) (Nat.succ_le_succ (c.partSize_le i))) hp hq
        have houter : ‖iteratedFDeriv ℝ c.length g (f p) - iteratedFDeriv ℝ c.length g (f q)‖ ≤
            2 * M * (D * s) := (hgJ.jet_sub_le hU hg hM hγ hγ₁ c.length_le (hmap hp) (hmap hq)).trans
          (mul_le_mul_of_nonneg_left himage (by positivity))
        apply (c.norm_compAlongOrderedFinpartition_sub_compAlongOrderedFinpartition_le
          (iteratedFDeriv ℝ c.length g (f p)) (iteratedFDeriv ℝ c.length g (f q)) a b).trans
        calc
          _ ≤ M * c.length * D ^ (c.length - 1) * (2 * D * s) +
              (2 * M * (D * s)) * D ^ c.length := by
            gcongr
            · exact hgJ.1 _ c.length_le _ (hmap hp)
            · exact max_le ha hb
            · exact hprod c le_rfl q hq
          _ = _ := by ring
      _ = T * (M * s) := (Finset.sum_mul ..).symm
      _ = (T * M) * s := (mul_assoc ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hM) hs

/-- Sharp estimate for the spatial velocity in the first implicit equation. The maps `I`
and `P` insert a displacement in the solved variables and extract the horizontal coordinates,
respectively. The graph `G` is evaluated jointly in the angular and base variables.

At order `m` the forward residual is used through order `m+1`, including its top Hölder
seminorm. Uniform bounds for the graph itself involve only positive derivatives through that
same order. The constant is chosen before the chart maps, velocity, and perturbation. -/
theorem exists_movingIntersectionVelocity_holderBound
    (m : ℕ) (K M D : ℝ) (I : X →L[ℝ] Z) (P : Z →L[ℝ] W)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : Set E} {U : Set Z} {V : Set W} {F : Z → Y} {δ : W → Y}
      {G : E → Z} {v : E → X} {γ ε : ℝ},
      Convex ℝ S → Convex ℝ U → Convex ℝ V → MapsTo G S U → MapsTo (P ∘ G) S V →
      0 ≤ γ → γ ≤ 1 → 0 ≤ ε →
      (∀ z ∈ U, ContDiffAt ℝ (m + 1 : ℕ) F z) → HorizontalHolderBound U F (m + 1) γ M →
      (∀ z ∈ V, ContDiffAt ℝ m δ z) → HorizontalHolderBound V δ m γ ε →
      (∀ p ∈ S, ContDiffAt ℝ (m + 1 : ℕ) G p) →
      (∀ j, 1 ≤ j → j ≤ m + 1 → ∀ p ∈ S, ‖iteratedFDeriv ℝ j G p‖ ≤ D) →
      (∀ p ∈ S, ContDiffAt ℝ m v p) →
      (∀ p ∈ S, ∀ᶠ x in 𝓝 p, ((fderiv ℝ F (G x)).comp I) (v x) = -δ (P (G x))) →
      (∀ p ∈ S, ∀ w, ‖w‖ ≤ K * ‖((fderiv ℝ F (G p)).comp I) w‖) →
      HorizontalHolderBound S v m γ (C * ε) := by
  let L := (ContinuousLinearMap.compL ℝ X Z Y).flip I
  let D' : ℝ := max 1 (‖P‖ * D)
  obtain ⟨C₁, hC₁, hcoeff⟩ := exists_composition_holderBound (E := E) (X := Z) (Y := Z →L[ℝ] Y)
    m D hD
  obtain ⟨C₂, hC₂, hforce⟩ := exists_composition_holderBound (E := E) (X := W) (Y := Y)
    m D' (le_max_left ..)
  obtain ⟨C₃, hC₃, hsolve⟩ := exists_implicitVariation_holderBound (E := E) (X := X) (Y := Y)
    m K (‖L‖ * (C₁ * M)) hK (by positivity)
  refine ⟨C₃ * C₂, mul_nonneg hC₃ hC₂, ?_⟩
  intro S U V F δ G v γ ε hS hU hV hGmap hPmap hγ hγ₁ hε hF hFJ hδ hδJ hG hGJ hv he hL
  have hDF (z : Z) (hz : z ∈ U) : ContDiffAt ℝ m (fderiv ℝ F) z := (hF z hz).fderiv_right (by simp)
  have hGm (p : E) (hp : p ∈ S) : ContDiffAt ℝ m G p := (hG p hp).of_le (Nat.cast_le.mpr (by omega))
  have hB (p : E) (hp : p ∈ S) : ContDiffAt ℝ m (fderiv ℝ F ∘ G) p :=
    (hDF _ (hGmap hp)).comp p (hGm p hp)
  have hA := (hcoeff hS hU hGmap hM hγ hγ₁ hDF hG hGJ hFJ.fderiv).linear_comp hB L
  have hPG (p : E) (hp : p ∈ S) : ContDiffAt ℝ (m + 1 : ℕ) (P ∘ G) p :=
    P.contDiff.contDiffAt.comp p (hG p hp)
  have hPGJ (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m + 1) (p : E) (hp : p ∈ S) :
      ‖iteratedFDeriv ℝ j (P ∘ G) p‖ ≤ D' :=
    (P.norm_iteratedFDeriv_comp_left (hG p hp) (Nat.cast_le.mpr hjm)).trans
      ((mul_le_mul_of_nonneg_left (hGJ j hj hjm p hp) (norm_nonneg _)).trans (le_max_right ..))
  have hb := hforce hS hV hPmap hε hγ hγ₁ hδ hPG hPGJ hδJ
  have hb' : HorizontalHolderBound S (-(δ ∘ (P ∘ G))) m γ (C₂ * ε) := by
    refine ⟨fun j hj p hp ↦ ?_, fun p hp q hq ↦ ?_⟩
    · rw [iteratedFDeriv_neg_apply, norm_neg]
      exact hb.1 j hj p hp
    · rw [iteratedFDeriv_neg_apply, iteratedFDeriv_neg_apply, neg_sub_neg, norm_sub_rev]
      exact hb.2 p hp q hq
  rw [mul_assoc]
  exact hsolve hS hγ hγ₁ (mul_nonneg hC₂ hε) (fun p hp ↦ L.contDiff.contDiffAt.comp p (hB p hp))
    hv (fun p hp ↦ ((hδ _ (hPmap hp)).comp p ((hPG p hp).of_le (Nat.cast_le.mpr (by omega)))).neg)
    he hL hA hb'

end Schauder.Analyticity
