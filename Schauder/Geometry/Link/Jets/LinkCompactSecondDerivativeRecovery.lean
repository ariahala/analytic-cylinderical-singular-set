import Schauder.Geometry.Link.Jets.LinkCompactProjectionDerivativeBounds
import Schauder.Geometry.Link.Jets.LinkProjectedSectionSecondDerivRecovery
import Schauder.Geometry.Link.Jets.LinkSphericalLocalFirstDerivativeRecovery
import Schauder.Geometry.Link.Charts.LinkChartChristoffelSmooth

namespace Schauder

open scoped BigOperators Topology

noncomputable section

-- Reuse the operator-space instances when forming the second projection derivative.
noncomputable local instance {l d : ℕ} :
    NormedAddCommGroup (Vec l →L[ℝ] Vec d →L[ℝ] Vec d) :=
  inferInstance

noncomputable local instance {l d : ℕ} :
    NormedSpace ℝ (Vec l →L[ℝ] Vec d →L[ℝ] Vec d) :=
  inferInstance

-- The corresponding helper in the first-derivative module is private.
-- Use a general codomain here so the outer slot can take values in linear maps.
private theorem norm_le_dimension_mul_of_coordinate_bound {l : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : Vec l →L[ℝ] F) {M : ℝ} (hM : 0 ≤ M)
    (hD : ∀ a : Fin l, ‖D (EuclideanSpace.single a 1)‖ ≤ M) :
    ‖D‖ ≤ (l : ℝ) * M := by
  let e := EuclideanSpace.basisFun (Fin l) ℝ
  refine D.opNorm_le_bound (mul_nonneg (Nat.cast_nonneg _) hM) fun v => ?_
  have hrepr : D v = ∑ a : Fin l, (e.repr v a) • D (e a) := by
    calc
      D v = D (∑ a : Fin l, (e.repr v a) • e a) := by rw [e.sum_repr]
      _ = _ := by simp only [map_sum, map_smul]
  calc
    ‖D v‖ ≤ ∑ a : Fin l, ‖(e.repr v a) • D (e a)‖ := by
      rw [hrepr]
      exact norm_sum_le _ _
    _ ≤ ∑ _a : Fin l, ‖v‖ * M := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [norm_smul]
      have ha : ‖D (e a)‖ ≤ M := by
        simpa only [e, EuclideanSpace.basisFun_apply] using hD a
      exact mul_le_mul ((PiLp.norm_apply_le (e.repr v) a).trans_eq (e.repr.norm_map v))
        ha (norm_nonneg _) (norm_nonneg v)
    _ = (l : ℝ) * M * ‖v‖ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

private theorem exists_nonneg_bound_on_compact {E : Type*} [TopologicalSpace E]
    {K : Set E} (hK : IsCompact K) {f : E → ℝ} (hf : ContinuousOn f K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K, f p ≤ M := by
  obtain ⟨m, hm⟩ := (hK.image_of_continuousOn hf).bddAbove
  exact ⟨max 0 m, le_max_left _ _, fun p hp =>
    (hm (Set.mem_image_of_mem f hp)).trans (le_max_right _ _)⟩

private theorem fderiv_clm_apply_at {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {P : E → F →L[ℝ] G} {u : E → F} {p : E}
    (hP : DifferentiableAt ℝ P p) (hu : DifferentiableAt ℝ u p) (v : E) :
    fderiv ℝ (fun q => P q (u q)) p v =
      (fderiv ℝ P p v) (u p) + P p (fderiv ℝ u p v) := by
  have h := (hP.hasFDerivAt.clm_apply hu.hasFDerivAt).fderiv
  simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, add_comm] using
    congrArg (fun D : E →L[ℝ] G => D v) h

private theorem fderiv_directional_fderiv_at {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E → F} {p : E} (hu : DifferentiableAt ℝ (fderiv ℝ u) p) (v w : E) :
    fderiv ℝ (fun q => fderiv ℝ u q w) p v = fderiv ℝ (fderiv ℝ u) p v w := by
  have hw : HasFDerivAt (fun _ : E => w) (0 : E →L[ℝ] E) p :=
    hasFDerivAt_const (x := p) w
  rw [fderiv_clm_apply_at hu hw.differentiableAt v, hw.fderiv,
    ContinuousLinearMap.zero_apply, map_zero, add_zero]

-- Elaborate the compact projection bounds independently of the section derivatives.
private theorem exists_separate_projection_derivative_bounds_on_compact {l d : ℕ}
    {V K : Set (Vec l)} (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    (P : Vec l → Vec d →L[ℝ] Vec d) (hP : ContDiffOn ℝ 2 P V) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ K,
      ‖fderiv ℝ P q‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ P) q‖ ≤ M := by
  obtain ⟨M, hM, hsum⟩ :=
    exists_bound_projection_fderiv_fderiv_on_compact
      (l := l) (d := d) (U := V) (K := K) hV hK hKV P hP
  refine ⟨M, hM, fun q hq => ?_⟩
  have hqsum := hsum q hq
  constructor
  · exact (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (fderiv ℝ P) q))).trans hqsum
  · exact (le_add_of_nonneg_left (norm_nonneg (fderiv ℝ P q))).trans hqsum

-- Isolate the coordinate argument from compactness. The number M bounds
-- only the chart coefficients, never the section or any of its derivatives.
set_option maxHeartbeats 4000000 in
private theorem exists_coordinateJet_bound_of_coefficient_bounds
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (M : ℝ) (hM : 0 ≤ M) :
    let P : Vec l → Vec d →L[ℝ] Vec d :=
      fun q => (sphericalNormalFiber Γ (A.param i q)).starProjection
    let DP : Vec l → Vec l →L[ℝ] (Vec d →L[ℝ] Vec d) := fderiv ℝ P
    let HP : Vec l → Vec l →L[ℝ] (Vec l →L[ℝ] (Vec d →L[ℝ] Vec d)) := fderiv ℝ DP
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : SmoothNormalSection A) (p : Vec l),
      p ∈ (A.param i).source →
      ‖P p‖ ≤ M → ‖DP p‖ ≤ M → ‖HP p‖ ≤ M →
      (∀ a b c : Fin l, ‖linkChristoffel (A.param i) p a b c‖ ≤ M) →
      ‖fderiv ℝ (fderiv ℝ (fun q : Vec l => (u.val ((A.param i) q)).val)) p‖ ≤
        C * (‖u.val ((A.param i) p)‖ +
          ‖fderiv ℝ (fun q : Vec l => (u.val ((A.param i) q)).val) p‖ +
          ∑ I : Fin 2 → Fin l, ‖linkChartJet (A.param i) u.val 2 p I‖) := by
  classical
  intro P DP HP
  have hM₂ : 0 ≤ M * M := mul_nonneg hM hM
  let A₀ : ℝ := M + (M * M + M * M)
  have hA₀ : 0 ≤ A₀ := add_nonneg hM (add_nonneg hM₂ hM₂)
  let B : ℝ := (l : ℝ) * (M * M) + M * M + (M * M + M * M)
  have hB : 0 ≤ B :=
    add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hM₂) hM₂)
      (add_nonneg hM₂ hM₂)
  let C₀ : ℝ := 1 + A₀ + B
  have hC₀ : 0 ≤ C₀ := add_nonneg (add_nonneg zero_le_one hA₀) hB
  have hl : 0 ≤ (l : ℝ) := Nat.cast_nonneg _
  refine ⟨(l : ℝ) * ((l : ℝ) * C₀), mul_nonneg hl (mul_nonneg hl hC₀), ?_⟩
  intro u p hp hPp hDPp hHPp hΓp
  let U (q : Vec l) : Vec d := (u.val (A.param i q)).val
  let D := fderiv ℝ U p
  let H := fderiv ℝ (fderiv ℝ U) p
  let S : ℝ := ∑ I : Fin 2 → Fin l, ‖linkChartJet (A.param i) u.val 2 p I‖
  let T : ℝ := ‖U p‖ + ‖D‖ + S
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hT : 0 ≤ T := add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hS
  change ‖H‖ ≤ (l : ℝ) * ((l : ℝ) * C₀) * T

  have hsource : (A.param i).source ∈ 𝓝 p :=
    (A.param i).open_source.mem_nhds hp
  have hP : ContDiffAt ℝ 2 P p :=
    A.contDiffAt_sphericalNormalProjection hsphere hp 2
  have hU : ContDiffAt ℝ 2 U p := (u.property i 2).contDiffAt hsource
  have hUd : DifferentiableAt ℝ U p := hU.differentiableAt (by decide)
  have hPd : DifferentiableAt ℝ P p := hP.differentiableAt (by decide)
  have hDU₁ : ContDiffAt ℝ 1 (fderiv ℝ U) p := hU.fderiv_right (by decide)
  have hDU : DifferentiableAt ℝ (fderiv ℝ U) p := hDU₁.differentiableAt (by decide)
  have hDP₁ : ContDiffAt ℝ 1 DP p := hP.fderiv_right (by decide)
  have hDPd : DifferentiableAt ℝ DP p := hDP₁.differentiableAt (by decide)
  have hfixed : (fun q => P q (U q)) =ᶠ[𝓝 p] U := by
    filter_upwards [hsource] with q _
    exact (sphericalNormalFiber Γ (A.param i q)).starProjection_eq_self_iff.mpr
      (u.val (A.param i q)).property
  have hprojId (z : Vec d) : P p (P p z) = P p z :=
    (sphericalNormalFiber Γ (A.param i p)).starProjection_eq_self_iff.mpr
      ((sphericalNormalFiber Γ (A.param i p)).orthogonalProjectionOnto z).property

  let e (a : Fin l) : Vec l := EuclideanSpace.single a 1
  have he (a : Fin l) : ‖e a‖ = 1 := by
    simpa only [e, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin l) ℝ).orthonormal.norm_eq_one a
  have hcoord {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (L : Vec l →L[ℝ] F) (a : Fin l) : ‖L (e a)‖ ≤ ‖L‖ := by
    simpa only [he a, mul_one] using L.le_opNorm (e a)
  have hDcoord (b : Fin l) : ‖D (e b)‖ ≤ ‖D‖ :=
    hcoord (F := Vec d) D b
  have hDPcoordNorm (a : Fin l) : ‖DP p (e a)‖ ≤ M :=
    (hcoord (F := Vec d →L[ℝ] Vec d) (DP p) a).trans hDPp
  have hHPcoordNorm (a b : Fin l) : ‖HP p (e a) (e b)‖ ≤ M :=
    (hcoord (F := Vec d →L[ℝ] Vec d) (HP p (e a)) b).trans
      ((hcoord (F := Vec l →L[ℝ] (Vec d →L[ℝ] Vec d)) (HP p) a).trans hHPp)
  have hDPcoord (a b : Fin l) : ‖DP p (e a) (D (e b))‖ ≤ M * ‖D‖ :=
    ((DP p (e a)).le_opNorm (D (e b))).trans
      (mul_le_mul (hDPcoordNorm a) (hDcoord b) (norm_nonneg _) hM)
  have hHPcoord (a b : Fin l) : ‖HP p (e a) (e b) (U p)‖ ≤ M * ‖U p‖ :=
    ((HP p (e a) (e b)).le_opNorm (U p)).trans
      (mul_le_mul_of_nonneg_right (hHPcoordNorm a b) (norm_nonneg _))
  have hPcoord (a : Fin l) : ‖P p (D (e a))‖ ≤ M * ‖D‖ :=
    ((P p).le_opNorm (D (e a))).trans
      (mul_le_mul hPp (hDcoord a) (norm_nonneg _) hM)

  -- Recover each first derivative appearing in the complementary part.
  have hDrec (b : Fin l) : ‖D (e b)‖ ≤ M * ‖D‖ + M * ‖U p‖ := by
    have h := norm_fderiv_le_projected_add_of_eventually_fixed hPd hUd hfixed (e b)
    rw [he b, mul_one] at h
    change ‖D (e b)‖ ≤ ‖P p (D (e b))‖ + ‖DP p‖ * ‖U p‖ at h
    exact h.trans (add_le_add (hPcoord b)
      (mul_le_mul_of_nonneg_right hDPp (norm_nonneg _)))
  let R : ℝ := M * (M * ‖D‖ + M * ‖U p‖)
  have hDPcoordRecovered (a b : Fin l) : ‖DP p (e a) (D (e b))‖ ≤ R :=
    ((DP p (e a)).le_opNorm (D (e b))).trans
      (mul_le_mul (hDPcoordNorm a) (hDrec b) (norm_nonneg _) hM)

  -- The unprojected portion follows by differentiating the fixed-section identity.
  have hcomplement (a b : Fin l) :
      H (e a) (e b) - P p (H (e a) (e b)) =
        HP p (e a) (e b) (U p) + DP p (e b) (D (e a)) + DP p (e a) (D (e b)) := by
    have hsecond := sub_projected_second_fderiv_eq_of_eventually_fixed
      hP hU hfixed (e a) (e b)
    have hUab : fderiv ℝ (fun q => fderiv ℝ U q (e b)) p (e a) = H (e a) (e b) :=
      fderiv_directional_fderiv_at hDU (e a) (e b)
    have hPab : fderiv ℝ (fun q => DP q (e b)) p (e a) = HP p (e a) (e b) :=
      fderiv_directional_fderiv_at hDPd (e a) (e b)
    change fderiv ℝ (fun q => fderiv ℝ U q (e b)) p (e a) -
        P p (fderiv ℝ (fun q => fderiv ℝ U q (e b)) p (e a)) =
      (fderiv ℝ (fun q => DP q (e b)) p (e a)) (U p) +
        DP p (e b) (D (e a)) + DP p (e a) (D (e b)) at hsecond
    rw [hUab, hPab] at hsecond
    exact hsecond

  -- Use the order-two recurrence, including its first-order Christoffel correction.
  let corr (a b : Fin l) : Vec d :=
    ∑ c : Fin l, linkChristoffel (A.param i) p a b c • P p (D (e c))
  have hjet (a b : Fin l) :
      linkChartJet (A.param i) u.val 2 p (Fin.cons a (fun _ : Fin 1 => b)) =
        P p (fderiv ℝ (fun q => P q (fderiv ℝ U q (e b))) p (e a)) - corr a b := by
    let I : Fin 2 → Fin l := Fin.cons a (fun _ : Fin 1 => b)
    have hhead : I 0 = a := by simp only [I, Fin.cons_zero]
    have htail : I 1 = b := by
      change I (Fin.succ (0 : Fin 1)) = b
      simp only [I, Fin.cons_succ]
    have hj := linkChartJet_two_eq (A.param i) u.val p I
    change linkChartJet (A.param i) u.val 2 p I =
      P p (fderiv ℝ (fun q => P q (fderiv ℝ U q (e (I 1)))) p (e (I 0))) -
        ∑ c : Fin l, linkChristoffel (A.param i) p (I 0) (I 1) c • P p (D (e c)) at hj
    rw [hhead, htail] at hj
    exact hj
  have hprojected (a b : Fin l) :
      P p (H (e a) (e b)) =
        linkChartJet (A.param i) u.val 2 p (Fin.cons a (fun _ : Fin 1 => b)) +
          corr a b - P p (DP p (e a) (D (e b))) := by
    have heConst : DifferentiableAt ℝ (fun _ : Vec l => e b) p := by fun_prop
    have hb : DifferentiableAt ℝ (fun q => fderiv ℝ U q (e b)) p :=
      hDU.clm_apply heConst
    have hEval :
        fderiv ℝ (fun q => P q (fderiv ℝ U q (e b))) p (e a) =
          DP p (e a) (D (e b)) + P p (H (e a) (e b)) := by
      rw [fderiv_clm_apply_at hPd hb (e a),
        fderiv_directional_fderiv_at hDU (e a) (e b)]
    have houter :
        P p (fderiv ℝ (fun q => P q (fderiv ℝ U q (e b))) p (e a)) =
          P p (DP p (e a) (D (e b))) + P p (H (e a) (e b)) := by
      calc
        _ = P p (DP p (e a) (D (e b)) + P p (H (e a) (e b))) :=
          congrArg (fun z : Vec d => P p z) hEval
        _ = _ := by
          rw [map_add (P p) (DP p (e a) (D (e b))) (P p (H (e a) (e b))),
            hprojId (H (e a) (e b))]
    have hj := hjet a b
    rw [houter] at hj
    rw [hj]
    abel

  have hcorr (a b : Fin l) : ‖corr a b‖ ≤ (l : ℝ) * (M * M) * ‖D‖ := by
    calc
      ‖corr a b‖ ≤ ∑ c : Fin l, ‖linkChristoffel (A.param i) p a b c • P p (D (e c))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _c : Fin l, M * (M * ‖D‖) := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [norm_smul]
        exact mul_le_mul (hΓp a b c) (hPcoord c) (norm_nonneg _) hM
      _ = (l : ℝ) * (M * M) * ‖D‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have herror (a b : Fin l) : ‖P p (DP p (e a) (D (e b)))‖ ≤ M * M * ‖D‖ := by
    rw [mul_assoc]
    exact ((P p).le_opNorm _).trans
      (mul_le_mul hPp (hDPcoord a b) (norm_nonneg _) hM)

  have hpair (a b : Fin l) : ‖H (e a) (e b)‖ ≤ C₀ * T := by
    let I : Fin 2 → Fin l := Fin.cons a (fun _ : Fin 1 => b)
    let z := H (e a) (e b)
    have hz : P p z + (z - P p z) = z := by abel
    have hprojBound : ‖P p z‖ ≤
        ‖linkChartJet (A.param i) u.val 2 p I‖ + (l : ℝ) * (M * M) * ‖D‖ +
          M * M * ‖D‖ := by
      change ‖P p (H (e a) (e b))‖ ≤ _
      rw [hprojected]
      exact (norm_sub_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl (hcorr a b))) (herror a b))
    have hcompBound : ‖z - P p z‖ ≤ M * ‖U p‖ + R + R := by
      change ‖H (e a) (e b) - P p (H (e a) (e b))‖ ≤ _
      rw [hcomplement]
      exact (norm_add_le _ _).trans
        (add_le_add
          ((norm_add_le _ _).trans (add_le_add (hHPcoord a b) (hDPcoordRecovered b a)))
          (hDPcoordRecovered a b))
    have hIS : ‖linkChartJet (A.param i) u.val 2 p I‖ ≤ S :=
      Finset.single_le_sum (fun J _ => norm_nonneg (linkChartJet (A.param i) u.val 2 p J))
        (Finset.mem_univ I)
    have hOne : 1 ≤ C₀ :=
      (le_add_of_nonneg_right hA₀).trans (le_add_of_nonneg_right hB)
    have hAC : A₀ ≤ C₀ :=
      (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right hB)
    have hBC : B ≤ C₀ := le_add_of_nonneg_left (add_nonneg zero_le_one hA₀)
    change ‖z‖ ≤ C₀ * T
    calc
      ‖z‖ = ‖P p z + (z - P p z)‖ := congrArg norm hz.symm
      _ ≤ ‖P p z‖ + ‖z - P p z‖ := norm_add_le _ _
      _ ≤ (‖linkChartJet (A.param i) u.val 2 p I‖ + (l : ℝ) * (M * M) * ‖D‖ +
          M * M * ‖D‖) + (M * ‖U p‖ + R + R) :=
        add_le_add hprojBound hcompBound
      _ = ‖linkChartJet (A.param i) u.val 2 p I‖ + A₀ * ‖U p‖ + B * ‖D‖ := by
        dsimp only [A₀, B, R]
        ring
      _ ≤ 1 * S + A₀ * ‖U p‖ + B * ‖D‖ := by
        rw [one_mul]
        exact add_le_add (add_le_add hIS (le_rfl : A₀ * ‖U p‖ ≤ A₀ * ‖U p‖))
          (le_rfl : B * ‖D‖ ≤ B * ‖D‖)
      _ ≤ C₀ * S + C₀ * ‖U p‖ + C₀ * ‖D‖ :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right hOne hS)
          (mul_le_mul_of_nonneg_right hAC (norm_nonneg _)))
          (mul_le_mul_of_nonneg_right hBC (norm_nonneg _))
      _ = C₀ * T := by dsimp only [T]; ring

  have hslot (a : Fin l) : ‖H (e a)‖ ≤ (l : ℝ) * (C₀ * T) :=
    norm_le_dimension_mul_of_coordinate_bound (H (e a)) (mul_nonneg hC₀ hT) (hpair a)
  calc
    ‖H‖ ≤ (l : ℝ) * ((l : ℝ) * (C₀ * T)) :=
      norm_le_dimension_mul_of_coordinate_bound H (mul_nonneg hl (mul_nonneg hC₀ hT)) hslot
    _ = (l : ℝ) * ((l : ℝ) * C₀) * T := by ring

set_option maxHeartbeats 1000000 in
theorem LinkAtlas.exists_norm_fderiv_fderiv_le_coordinateJet_on_compact
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (K : Set (Vec l)) (hK : IsCompact K)
    (hKs : K ⊆ (A.param i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : SmoothNormalSection A) (p : Vec l), p ∈ K →
      ‖fderiv ℝ (fderiv ℝ (fun q : Vec l => (u.val ((A.param i) q)).val)) p‖ ≤
        C * (‖u.val ((A.param i) p)‖ +
          ‖fderiv ℝ (fun q : Vec l => (u.val ((A.param i) q)).val) p‖ +
          ∑ I : Fin 2 → Fin l, ‖linkChartJet (A.param i) u.val 2 p I‖) := by
  classical
  let P : Vec l → Vec d →L[ℝ] Vec d :=
    fun q => (sphericalNormalFiber Γ (A.param i q)).starProjection
  let DP : Vec l → Vec l →L[ℝ] (Vec d →L[ℝ] Vec d) := fderiv ℝ P
  let HP : Vec l → Vec l →L[ℝ] (Vec l →L[ℝ] (Vec d →L[ℝ] Vec d)) := fderiv ℝ DP
  have hP (q : Vec l) (hq : q ∈ (A.param i).source) : ContDiffAt ℝ 2 P q :=
    A.contDiffAt_sphericalNormalProjection hsphere hq 2
  have hPOn : ContDiffOn ℝ 2 P (A.param i).source :=
    fun q hq => (hP q hq).contDiffWithinAt
  obtain ⟨mP, hmP, hbP⟩ :=
    exists_separate_projection_derivative_bounds_on_compact
      (l := l) (d := d) (V := (A.param i).source) (K := K)
      (A.param i).open_source hK hKs P hPOn
  have hbDP (q : Vec l) (hq : q ∈ K) : ‖DP q‖ ≤ mP := (hbP q hq).1
  have hbHP (q : Vec l) (hq : q ∈ K) : ‖HP q‖ ≤ mP := (hbP q hq).2

  have hPc : ContinuousOn P K := hPOn.continuousOn.mono hKs
  have hPnorm : ContinuousOn (fun q => ‖P q‖) K :=
    continuous_norm.comp_continuousOn hPc
  obtain ⟨m₀, hm₀, hb₀⟩ := exists_nonneg_bound_on_compact hK hPnorm
  have hΓbound (a b c : Fin l) :
      ∃ m : ℝ, 0 ≤ m ∧ ∀ q ∈ K, ‖linkChristoffel (A.param i) q a b c‖ ≤ m := by
    apply exists_nonneg_bound_on_compact hK
    exact continuous_norm.comp_continuousOn
      ((A.contDiffOn_linkChristoffel i a b c 0).continuousOn.mono hKs)
  choose mΓ hmΓ hbΓ using hΓbound
  let G : ℝ := ∑ a : Fin l, ∑ b : Fin l, ∑ c : Fin l, mΓ a b c
  have hG : 0 ≤ G :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      Finset.sum_nonneg fun c _ => hmΓ a b c
  have hmΓG (a b c : Fin l) : mΓ a b c ≤ G := by
    calc
      mΓ a b c ≤ ∑ j : Fin l, mΓ a b j :=
        Finset.single_le_sum (fun j _ => hmΓ a b j) (Finset.mem_univ c)
      _ ≤ ∑ j : Fin l, ∑ k : Fin l, mΓ a j k :=
        Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun k _ => hmΓ a j k)
          (Finset.mem_univ b)
      _ ≤ G :=
        Finset.single_le_sum
          (fun j _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun r _ => hmΓ j k r)
          (Finset.mem_univ a)
  let M : ℝ := m₀ + mP + G
  have hM : 0 ≤ M := add_nonneg (add_nonneg hm₀ hmP) hG
  have hmPM : mP ≤ M :=
    (le_add_of_nonneg_left hm₀).trans (le_add_of_nonneg_right hG)
  obtain ⟨C, hC, hcoordinate⟩ :=
    exists_coordinateJet_bound_of_coefficient_bounds A hsphere i M hM
  refine ⟨C, hC, ?_⟩
  intro u p hp
  have hPp : ‖P p‖ ≤ M :=
    (hb₀ p hp).trans
      ((le_add_of_nonneg_right hmP).trans (le_add_of_nonneg_right hG))
  have hDPp : ‖DP p‖ ≤ M := (hbDP p hp).trans hmPM
  have hHPp : ‖HP p‖ ≤ M := (hbHP p hp).trans hmPM
  have hΓp (a b c : Fin l) : ‖linkChristoffel (A.param i) p a b c‖ ≤ M :=
    ((hbΓ a b c p hp).trans (hmΓG a b c)).trans
      (le_add_of_nonneg_left (add_nonneg hm₀ hmP))
  exact hcoordinate u p (hKs hp) hPp hDPp hHPp hΓp

end

end Schauder
