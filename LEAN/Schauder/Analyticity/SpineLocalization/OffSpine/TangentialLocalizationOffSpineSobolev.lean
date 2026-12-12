import Schauder.Analyticity.SpineLocalization.OffSpine.TangentialLocalizationOffSpineRealIndexed
import Schauder.Analysis.Holder.CoordinateArrayBounds

/-!
# Off-spine estimates for the normalized angular Sobolev lifts
-/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped BigOperators ContDiff Laplacian NNReal Topology

noncomputable section

private theorem exists_holderBoundOn_extend_subtype {X F : Type*}
    [PseudoMetricSpace X] [NormedAddCommGroup F] {W : Set X} {K α : ℝ≥0}
    (u : W → F) (hsize : ∀ x, ‖u x‖ ≤ (K : ℝ)) (hholder : HolderWith K α u) :
    ∃ g : X → F, (∀ x (hx : x ∈ W), g x = u ⟨x, hx⟩) ∧ HolderBoundOn α W g K := by
  classical
  let g (x : X) := if hx : x ∈ W then u ⟨x, hx⟩ else 0
  have hg (x : X) (hx : x ∈ W) : g x = u ⟨x, hx⟩ := dif_pos hx
  refine ⟨g, hg, ⟨fun x hx => (hg x hx).symm ▸ hsize ⟨x, hx⟩, ?_⟩⟩
  intro x hx y hy
  rw [hg x hx, hg y hy]
  exact hholder ⟨x, hx⟩ ⟨y, hy⟩

private theorem holderBoundOn_piLp_two {X ι E : Type*} [PseudoMetricSpace X] [Fintype ι]
    [NormedAddCommGroup E] {W : Set X} {M α : ℝ≥0} {u : ι → X → E}
    (hu : ∀ i, HolderBoundOn α W (u i) M) :
    HolderBoundOn α W (fun x => WithLp.toLp 2 (fun i => u i x))
      ((Fintype.card ι : ℝ≥0) * M) := by
  classical
  refine ⟨?_, HolderOnWith.of_dist_le ?_⟩
  · intro x hx
    calc
      ‖WithLp.toLp 2 (fun i => u i x)‖ ≤ ∑ i, ‖u i x‖ := norm_piLp_two_le_sum _
      _ ≤ ∑ _ : ι, (M : ℝ) := Finset.sum_le_sum fun i _ => (hu i).norm_le x hx
      _ = (↑((Fintype.card ι : ℝ≥0) * M) : ℝ) := by simp
  · intro x hx y hy
    rw [dist_eq_norm, NNReal.coe_mul, mul_assoc]
    calc
      ‖WithLp.toLp 2 (fun i => u i x) - WithLp.toLp 2 (fun i => u i y)‖ ≤
          ∑ i, ‖u i x - u i y‖ := norm_piLp_two_le_sum _
      _ ≤ ∑ _ : ι, (M : ℝ) * dist x y ^ (α : ℝ) := Finset.sum_le_sum fun i _ => by
        simpa only [dist_eq_norm] using (hu i).holder.dist_le hx hy
      _ = _ := by simp

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

set_option maxHeartbeats 1000000 in
/-- The off-spine estimate reconstructs the higher Sobolev solution and first derivative
from the eigenvalue and square-root eigenvalue rows, with uniform graph bounds. The
Hessian rows give the weighted Hessian in the original Sobolev norm. -/
theorem exists_offSpine_sobolev_weighted_interior_estimate
    {ι : Type*} [Fintype ι] (φ : ContDiffBump (0 : V)) (k : ℕ)
    {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (e : OrthonormalBasis ι ℝ V) (i₀ : ι) (B D : ℝ≥0) :
    let v := e i₀
    let S := ball (0 : V) (1 / 8)
    let W := ball (0 : V) (1 / 16)
    let N : ℝ≥0 := Fintype.card ι
    ∃ C : ℝ≥0, ∀ (I E E₁ E₂ : Type*)
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
      [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
      (embed : I ↪ ℕ) (eigen : I → ℝ), (∀ i, 0 < eigen i) →
      ∀ (P : E ≃L[ℝ] lp (fun _ : I => ℝ) 2)
        (L₁ : E₁ →L[ℝ] E) (L₂ : E₂ →L[ℝ] E)
        (R₁ : lp (fun _ : I => ℝ) 2 →L[ℝ] E₁) (R₂ : lp (fun _ : I => ℝ) 2 →L[ℝ] E₂)
        (J : E₂ → E → Prop),
        ‖P.toContinuousLinearMap‖ ≤ B → ‖P.symm.toContinuousLinearMap‖ ≤ D →
        (∀ x, ‖R₁ x‖ ≤ (D : ℝ) * ‖x‖) → (∀ x, ‖R₂ x‖ ≤ (D : ℝ) * ‖x‖) →
        (∀ x i, √(eigen i) * P (L₁ (R₁ x)) i = x i) →
        (∀ x i, eigen i * P (L₂ (R₂ x)) i = x i) →
        (∀ u w, J u w ↔ ∀ i, P w i = eigen i * P (L₂ u) i) →
        ∀ (p : V) {ρ : ℝ}, 0 < ρ → ρ ≤ superlinearRadius v p →
          ∀ {q f : V → E} {M G : ℝ≥0},
            let T := fun x : V => p + ρ • x
            let U := ball p (ρ * (1 / 8))
            let ratio : ℝ≥0 := (ρ / superlinearRadius v p).toNNReal
            let r := superlinearRadius v
            ContDiffOn ℝ 2 q U →
            (∀ x ∈ U, ‖q x‖ ≤ M) →
            HolderBoundOn α S (fun x => f (T x)) G →
            (∀ y ∈ U, ∃ u : E₂, L₂ u = q y ∧ J u
              (r y ^ 2 • Δ q y + fderiv ℝ q y ((((k : ℝ) + 1) * r y) • v) - f y)) →
            let K : ℝ≥0 := C * (G + (ratio ^ 2)⁻¹ * M)
            ∃ (Q : V → E₂) (H₁ : V → PiLp 2 (fun _ : ι => E₁)),
              (∀ x ∈ W, L₂ (Q x) = q (T x)) ∧
              (∀ x ∈ W, ∀ i, L₁ (H₁ x i) = r (T x) • fderiv ℝ q (T x) (e i)) ∧
              HolderBoundOn α W Q K ∧ HolderBoundOn α W H₁ (N * K) ∧
              HolderBoundOn α W (fun x => WithLp.toLp 2 (fun i : ι =>
                WithLp.toLp 2 (fun j : ι => r (T x) ^ 2 •
                  fderiv ℝ (fun y => fderiv ℝ q y (e j)) (T x) (e i)))) (N * (N * K)) := by
  classical
  intro v S W N
  let Row := Unit ⊕ ι ⊕ (ι × ι)
  let terms : Row → SuperlinearResolventTerm V
    | .inl _ => .angular
    | .inr (.inl i) => .angularDeriv (e i)
    | .inr (.inr (i, j)) => .second (e i) (e j)
  obtain ⟨C, hC⟩ := exists_uniform_superlinear_offSpine_weighted_indexed_estimate
    φ k hα₀ hα₁ e i₀ terms
  refine ⟨D * C * B, ?_⟩
  intro I E E₁ E₂ _ _ _ _ _ _ embed eigen hEigen P L₁ L₂ R₁ R₂ J
    hP hP' hR₁ hR₂ hRow₁ hRow₂ hJ p ρ hρ hρp q f M G T U ratio r hq hM hf hGraph K
  let A := P.toContinuousLinearMap
  let Aq (y : V) := r y ^ 2 • Δ q y +
    fderiv ℝ q y ((((k : ℝ) + 1) * r y) • v) - f y
  let K₀ := C * (B * G + (ratio ^ 2)⁻¹ * (B * M))
  have hK : D * K₀ = K := by dsimp only [K₀, K]; ring
  have hmap : MapsTo T S U := mapsTo_exceptional_rescale_ball p hρ (1 / 8)
  have hWS : W ⊆ S := ball_subset_ball (by norm_num)
  have hAt (x : V) (hx : x ∈ U) : ContDiffAt ℝ 2 q x :=
    hq.contDiffAt (isOpen_ball.mem_nhds hx)
  have hPnorm : ‖A‖₊ ≤ B := by exact_mod_cast hP
  have hfA : HolderBoundOn α S (fun x => A (f (T x))) (B * G) :=
    (hf.clm A).mono (mul_le_mul_of_nonneg_right hPnorm G.coe_nonneg)
  have hdiag (x : V) (hx : x ∈ U) (i : I) : A (Aq x) i = eigen i * (A (q x)) i := by
    obtain ⟨u, hu, hJu⟩ := hGraph x hx
    have h := (hJ u (Aq x)).mp hJu i
    rwa [hu] at h
  have hEq (x : V) (hx : x ∈ U) : r x ^ 2 • Δ (A ∘ q) x +
      fderiv ℝ (A ∘ q) x ((((k : ℝ) + 1) * r x) • v) = A (f x) + A (Aq x) := by
    rw [(hAt x hx).laplacian_CLM_comp_left (l := A),
      A.fderiv_comp_left ((hAt x hx).differentiableAt (by norm_num)),
      ContinuousLinearMap.comp_apply]
    let a : ℝ := r x ^ 2
    let w : V := (((k : ℝ) + 1) * r x) • v
    change a • A (Δ q x) + A (fderiv ℝ q x w) = _
    have hsplit : a • Δ q x + fderiv ℝ q x w = f x + Aq x := by
      dsimp only [Aq, a, w]
      abel
    calc
      _ = A (a • Δ q x + fderiv ℝ q x w) := by simp only [map_add, map_smul]
      _ = _ := by rw [hsplit, map_add]
  have hrows (j : Row) := hC I embed eigen (fun i => (hEigen i).le) p hρ hρp
    (q := A ∘ q) (Aq := A ∘ Aq) (f := A ∘ f) (M := B * M) (G := B * G)
    (A.contDiff.comp_contDiffOn hq)
    (fun x hx => (A.le_of_opNorm_le hP _).trans (by
      push_cast
      exact mul_le_mul_of_nonneg_left (hM x hx) B.coe_nonneg)) hfA hdiag hEq j
  have htotal (j : Row) : ∃ F : V → lp (fun _ : I => ℝ) 2,
      (∀ x ∈ W, ∀ i, F x i = superlinearRealWeightedSpectralTerm (terms j) eigen v (A ∘ q) (T x) i) ∧
      HolderBoundOn α W F K₀ := by
    obtain ⟨F, hF, hs, hh⟩ := hrows j
    obtain ⟨g, hg, hb⟩ := exists_holderBoundOn_extend_subtype F hs hh
    exact ⟨g, fun x hx i => (congrArg (fun z : lp (fun _ : I => ℝ) 2 => z i) (hg x hx)).trans
      (hF ⟨x, hx⟩ i), hb⟩
  choose F hF hBound using htotal
  let Q (x : V) := R₂ (F (.inl ()) x)
  let g (i : ι) (x : V) := R₁ (F (.inr (.inl i)) x)
  let H₁ (x : V) := WithLp.toLp 2 (fun i => g i x)
  let h (i j : ι) (x : V) := P.symm (F (.inr (.inr (i, j))) x)
  have hFirst (x : V) (hx : x ∈ W) (w : V) : fderiv ℝ (A ∘ q) (T x) w =
      A (fderiv ℝ q (T x) w) := by
    rw [A.fderiv_comp_left ((hAt (T x) (hmap (hWS hx))).differentiableAt (by norm_num)),
      ContinuousLinearMap.comp_apply]
  have hSecond (x : V) (hx : x ∈ W) (w₁ w₂ : V) :
      fderiv ℝ (fun y => fderiv ℝ (A ∘ q) y w₂) (T x) w₁ =
        A (fderiv ℝ (fun y => fderiv ℝ q y w₂) (T x) w₁) := by
    have hat := hAt (T x) (hmap (hWS hx))
    have hnear : ∀ᶠ y in 𝓝 (T x), ContDiffAt ℝ 2 q y := hat.eventually (by norm_num)
    have heq : (fun y => fderiv ℝ (A ∘ q) y w₂) =ᶠ[𝓝 (T x)]
        A ∘ (fun y => fderiv ℝ q y w₂) := by
      filter_upwards [hnear] with y hy
      change fderiv ℝ (A ∘ q) y w₂ = A (fderiv ℝ q y w₂)
      rw [A.fderiv_comp_left (hy.differentiableAt (by norm_num)), ContinuousLinearMap.comp_apply]
    have hd : DifferentiableAt ℝ (fun y => fderiv ℝ q y w₂) (T x) :=
      ((hat.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
        (by norm_num)
    rw [heq.fderiv_eq, A.fderiv_comp_left hd, ContinuousLinearMap.comp_apply]
  have hgBound (i : ι) : HolderBoundOn α W (g i) K := by
    have hR : ‖R₁‖₊ ≤ D := by
      exact_mod_cast R₁.opNorm_le_bound D.coe_nonneg hR₁
    rw [← hK]
    exact ((hBound (.inr (.inl i))).clm R₁).mono (mul_le_mul_of_nonneg_right hR K₀.coe_nonneg)
  have hhBound (i j : ι) : HolderBoundOn α W (h i j) K := by
    have hR : ‖P.symm.toContinuousLinearMap‖₊ ≤ D := by exact_mod_cast hP'
    rw [← hK]
    exact ((hBound (.inr (.inr (i, j)))).clm P.symm.toContinuousLinearMap).mono
      (mul_le_mul_of_nonneg_right hR K₀.coe_nonneg)
  refine ⟨Q, H₁, ?_, ?_, ?_, holderBoundOn_piLp_two hgBound, ?_⟩
  · intro x hx
    apply P.injective
    apply lp.ext
    funext a
    apply mul_left_cancel₀ (hEigen a).ne'
    change eigen a * P (L₂ (R₂ (F (.inl ()) x))) a = _
    rw [hRow₂, hF _ x hx a]
    simp only [terms, superlinearRealWeightedSpectralTerm, SuperlinearResolventTerm.baseOrder,
      pow_zero, one_mul]
    rfl
  · intro x hx i
    apply P.injective
    apply lp.ext
    funext a
    apply mul_left_cancel₀ (Real.sqrt_pos.2 (hEigen a)).ne'
    change √(eigen a) * P (L₁ (R₁ (F (.inr (.inl i)) x))) a = _
    rw [hRow₁, hF _ x hx a]
    change r (T x) ^ 1 * (√(eigen a) * fderiv ℝ (A ∘ q) (T x) (e i) a) =
      √(eigen a) * A (r (T x) • fderiv ℝ q (T x) (e i)) a
    simp only [pow_one, hFirst x hx, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    ring
  · have hR : ‖R₂‖₊ ≤ D := by
      exact_mod_cast R₂.opNorm_le_bound D.coe_nonneg hR₂
    rw [← hK]
    exact ((hBound (.inl ())).clm R₂).mono (mul_le_mul_of_nonneg_right hR K₀.coe_nonneg)
  · refine (holderBoundOn_piLp_two (fun i => holderBoundOn_piLp_two (hhBound i))).congr ?_
    intro x hx
    apply PiLp.ext
    intro i
    apply PiLp.ext
    intro j
    apply P.injective
    apply lp.ext
    funext a
    change P (P.symm (F (.inr (.inr (i, j))) x)) a =
      A (r (T x) ^ 2 • fderiv ℝ (fun y => fderiv ℝ q y (e j)) (T x) (e i)) a
    rw [P.apply_symm_apply, hF _ x hx a]
    change r (T x) ^ 2 * fderiv ℝ (fun y => fderiv ℝ (A ∘ q) y (e j)) (T x) (e i) a = _
    simp only [hSecond x hx, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]

end

end Schauder.Analyticity
