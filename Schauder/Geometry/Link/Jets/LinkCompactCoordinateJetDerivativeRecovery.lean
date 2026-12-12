import Schauder.Geometry.Link.Jets.LinkChartJetSmooth
import Schauder.Geometry.Link.Charts.LinkChartChristoffelSmooth
import Schauder.Geometry.Link.Jets.LinkProjectedSectionDerivRecovery

namespace Schauder

open Filter
open scoped BigOperators Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem opNorm_le_dimension_mul_of_basis_bound {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : Vec n →L[ℝ] F) {M : ℝ}
    (hM : 0 ≤ M) (hD : ∀ a : Fin n, ‖D (EuclideanSpace.single a 1)‖ ≤ M) :
    ‖D‖ ≤ (n : ℝ) * M := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  refine D.opNorm_le_bound (mul_nonneg (Nat.cast_nonneg _) hM) fun v => ?_
  have hrepr : D v = ∑ a : Fin n, (e.repr v a) • D (e a) := by
    calc
      D v = D (∑ a : Fin n, (e.repr v a) • e a) := by rw [e.sum_repr]
      _ = _ := by simp only [map_sum, map_smul]
  calc
    ‖D v‖ ≤ ∑ a : Fin n, ‖(e.repr v a) • D (e a)‖ := by
      rw [hrepr]
      exact norm_sum_le _ _
    _ ≤ ∑ _a : Fin n, ‖v‖ * M := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [norm_smul]
      have ha : ‖D (e a)‖ ≤ M := by
        simpa only [e, EuclideanSpace.basisFun_apply] using hD a
      exact mul_le_mul ((PiLp.norm_apply_le (e.repr v) a).trans_eq (e.repr.norm_map v))
        ha (norm_nonneg _) (norm_nonneg _)
    _ = (n : ℝ) * M * ‖v‖ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

private theorem coordinateJet_opNorm_le (D : Vec l →L[ℝ] Vec d) {M : ℝ}
    (hM : 0 ≤ M) (hD : ∀ a : Fin l, ‖D (EuclideanSpace.single a 1)‖ ≤ M) :
    ‖D‖ ≤ (l : ℝ) * M :=
  opNorm_le_dimension_mul_of_basis_bound D hM hD

private theorem coordinateJet_le_sum {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ k, 0 ≤ f k) (k : ι) : f k ≤ ∑ t : ι, f t := by
  classical
  exact Finset.single_le_sum (fun t _ => hf t) (Finset.mem_univ k)

-- Take norms only after evaluating in both slots, then recover the operator norm.
private theorem exists_nested_opNorm_bound_on_compact
    {K : Set (Vec l)} (hK : IsCompact K)
    {D : Vec l → Vec l →L[ℝ] (Vec d →L[ℝ] Vec d)} (hD : ContinuousOn D K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ K, ‖D q‖ ≤ M := by
  classical
  let e (a : Fin l) : Vec l := EuclideanSpace.single a 1
  let v (b : Fin d) : Vec d := EuclideanSpace.single b 1
  have hbounded (a : Fin l) (b : Fin d) :
      ∃ m : ℝ, ∀ q ∈ K, ‖D q (e a) (v b)‖ ≤ m := by
    have ha : ContinuousOn (fun q => D q (e a)) K :=
      (ContinuousLinearMap.apply ℝ (Vec d →L[ℝ] Vec d) (e a)).continuous.comp_continuousOn hD
    have hab : ContinuousOn (fun q => D q (e a) (v b)) K :=
      (ContinuousLinearMap.apply ℝ (Vec d) (v b)).continuous.comp_continuousOn ha
    let f (q : Vec l) : ℝ := ‖D q (e a) (v b)‖
    have hnorm : Continuous (fun z : Vec d => ‖z‖) := continuous_norm
    have hf : ContinuousOn f K := hnorm.comp_continuousOn hab
    obtain ⟨m, hm⟩ := (hK.image_of_continuousOn hf).bddAbove
    exact ⟨m, fun q hq => hm (Set.mem_image_of_mem f hq)⟩
  choose m hm using hbounded
  let bnd (t : Fin l × Fin d) : ℝ := max 0 (m t.1 t.2)
  let S : ℝ := ∑ t, bnd t
  have hbnd (t : Fin l × Fin d) : 0 ≤ bnd t := le_max_left _ _
  have hS : 0 ≤ S := Finset.sum_nonneg fun t _ => hbnd t
  have hdS : 0 ≤ (d : ℝ) * S := mul_nonneg (Nat.cast_nonneg _) hS
  refine ⟨(l : ℝ) * ((d : ℝ) * S), mul_nonneg (Nat.cast_nonneg _) hdS, ?_⟩
  intro q hq
  apply opNorm_le_dimension_mul_of_basis_bound (D q) hdS
  intro a
  change ‖D q (e a)‖ ≤ (d : ℝ) * S
  apply opNorm_le_dimension_mul_of_basis_bound (D q (e a)) hS
  intro b
  change ‖D q (e a) (v b)‖ ≤ S
  exact (hm a b q hq).trans
    ((show m a b ≤ bnd (a, b) from le_max_right _ _).trans
      (coordinateJet_le_sum bnd hbnd (a, b)))

theorem linkChartJet_mem_sphericalNormalFiber (x : Vec l → Γ)
    (u : NormalSection Γ) (q : Vec l) (n : ℕ) (J : Fin n → Fin l) :
    linkChartJet x u n q J ∈ sphericalNormalFiber Γ (x q) := by
  let N := sphericalNormalFiber Γ (x q)
  induction n with
  | zero =>
    exact (u (x q)).property
  | succ n ih =>
    let J' : Fin n → Fin l := fun b => J b.succ
    change (N.orthogonalProjectionOnto
      (chartPartial (J 0) (fun r => linkChartJet x u n r J') q)).val -
        (∑ b : Fin n, ∑ c : Fin l, linkChristoffel x q (J 0) (J' b) c •
          linkChartJet x u n q (Function.update J' b c)) ∈ N
    refine N.sub_mem (N.orthogonalProjectionOnto _).property ?_
    apply N.sum_mem
    intro b _
    apply N.sum_mem
    intro c _
    exact N.smul_mem _ (ih (Function.update J' b c))

private theorem exists_christoffel_bound_on_compact (A : LinkAtlas l Γ)
    (i : Fin A.count) {K : Set (Vec l)}
    (hK : IsCompact K) (hKs : K ⊆ (A.param i).source) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (a b c : Fin l) (q : Vec l), q ∈ K →
      ‖linkChristoffel (A.param i) q a b c‖ ≤ B := by
  classical
  let x := A.param i
  have hbounded (a b c : Fin l) :
      ∃ B : ℝ, ∀ q ∈ K, ‖linkChristoffel x q a b c‖ ≤ B := by
    let f (q : Vec l) : ℝ := ‖linkChristoffel x q a b c‖
    have hcont : ContinuousOn f K :=
      continuous_norm.comp_continuousOn
        ((A.contDiffOn_linkChristoffel i a b c 0).continuousOn.mono hKs)
    obtain ⟨B, hB⟩ := (hK.image_of_continuousOn hcont).bddAbove
    exact ⟨B, fun q hq => hB (Set.mem_image_of_mem f hq)⟩
  choose B₀ hB₀ using hbounded
  let bnd (t : Fin l × Fin l × Fin l) : ℝ := max 0 (B₀ t.1 t.2.1 t.2.2)
  let B : ℝ := ∑ t, bnd t
  have hbnd (t : Fin l × Fin l × Fin l) : 0 ≤ bnd t := le_max_left _ _
  refine ⟨B, Finset.sum_nonneg (fun t _ => hbnd t), ?_⟩
  intro a b c q hq
  exact (hB₀ a b c q hq).trans
    ((show B₀ a b c ≤ bnd (a, b, c) from le_max_right _ _).trans
      (coordinateJet_le_sum bnd hbnd (a, b, c)))

private theorem linkChartJet_cons_eq (x : Vec l → Γ) (u : NormalSection Γ)
    (p : Vec l) (j : ℕ) (a : Fin l) (I : Fin j → Fin l) :
    linkChartJet x u (j + 1) p (Fin.cons a I) =
      (sphericalNormalFiber Γ (x p)).starProjection
        (chartPartial a (fun q => linkChartJet x u j q I) p) -
        ∑ b : Fin j, ∑ c : Fin l,
          linkChristoffel x p a (I b) c • linkChartJet x u j p (Function.update I b c) := by
  let J : Fin (j + 1) → Fin l := Fin.cons a I
  let N := sphericalNormalFiber Γ (x p)
  change N.starProjection
      (chartPartial (J 0) (fun q => linkChartJet x u j q (fun b => J b.succ)) p) -
      (∑ b : Fin j, ∑ c : Fin l, linkChristoffel x p (J 0) (J b.succ) c •
        linkChartJet x u j p (Function.update (fun k => J k.succ) b c)) = _
  simp only [J, Fin.cons_zero, Fin.cons_succ] <;> rfl

set_option maxHeartbeats 8000000 in
theorem LinkAtlas.exists_norm_fderiv_linkChartJet_le_on_compact
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (j : ℕ) {K : Set (Vec l)}
    (hK : IsCompact K) (hKs : K ⊆ (A.param i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : SmoothNormalSection A) (p : Vec l), p ∈ K →
      ∀ I : Fin j → Fin l,
        ‖fderiv ℝ (fun q => linkChartJet (A.param i) u.val j q I) p‖ ≤
          C * ((∑ J : Fin j → Fin l, ‖linkChartJet (A.param i) u.val j p J‖) +
            ∑ J : Fin (j + 1) → Fin l, ‖linkChartJet (A.param i) u.val (j + 1) p J‖) := by
  classical
  let x := A.param i
  let P (q : Vec l) := (sphericalNormalFiber Γ (x q)).starProjection
  have hPcont (q : Vec l) (hq : q ∈ x.source) : ContDiffAt ℝ 1 P q :=
    A.contDiffAt_sphericalNormalProjection hsphere hq 1
  have hDP : ContinuousOn (fderiv ℝ P) K := fun q hq =>
    ((hPcont q (hKs hq)).continuousAt_fderiv (by norm_num)).continuousWithinAt
  obtain ⟨M, hM, hDPbound⟩ := exists_nested_opNorm_bound_on_compact hK hDP
  obtain ⟨B, hB, hcoeff⟩ := exists_christoffel_bound_on_compact A i hK hKs
  let L : ℝ := (j : ℝ) * (l : ℝ) * B
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hB
  let F : ℝ := 1 + L + M
  have hF : 0 ≤ F := add_nonneg (add_nonneg zero_le_one hL) hM
  let C : ℝ := (l : ℝ) * F
  refine ⟨C, mul_nonneg (Nat.cast_nonneg _) hF, ?_⟩
  intro u p hp I
  let W (J : Fin j → Fin l) (q : Vec l) := linkChartJet x u.val j q J
  let V (J : Fin (j + 1) → Fin l) := linkChartJet x u.val (j + 1) p J
  let D := fderiv ℝ (W I) p
  let S : ℝ := ∑ J : Fin j → Fin l, ‖W J p‖
  let T : ℝ := ∑ J : Fin (j + 1) → Fin l, ‖V J‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hvalue (J : Fin j → Fin l) : ‖W J p‖ ≤ S :=
    coordinateJet_le_sum (fun J => ‖W J p‖) (fun _ => norm_nonneg _) J
  have hnext (J : Fin (j + 1) → Fin l) : ‖V J‖ ≤ T :=
    coordinateJet_le_sum (fun J => ‖V J‖) (fun _ => norm_nonneg _) J
  have hW : DifferentiableAt ℝ (W I) p :=
    ((A.contDiffOn_linkChartJet hsphere u i j I 1).contDiffAt
      (x.open_source.mem_nhds (hKs hp))).differentiableAt (by norm_num)
  have hfixed : (fun q => P q (W I q)) =ᶠ[𝓝 p] W I :=
    Filter.Eventually.of_forall fun q =>
      (sphericalNormalFiber Γ (x q)).starProjection_eq_self_iff.mpr
        (linkChartJet_mem_sphericalNormalFiber x u.val q j I)
  have hDp : ‖fderiv ℝ P p‖ ≤ M := hDPbound p hp

  -- Recover the projected derivative from the leading slot of the successor jet.
  let R (a : Fin l) : Vec d :=
    ∑ b : Fin j, ∑ c : Fin l,
      linkChristoffel x p a (I b) c • W (Function.update I b c) p
  have hcorr (a : Fin l) : ‖R a‖ ≤ L * S := by
    calc
      ‖R a‖ ≤ ∑ b : Fin j, ‖∑ c : Fin l,
          linkChristoffel x p a (I b) c • W (Function.update I b c) p‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _b : Fin j, ∑ _c : Fin l, B * S := by
        refine Finset.sum_le_sum fun b _ => ?_
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
        rw [norm_smul]
        exact mul_le_mul (hcoeff a (I b) c p hp)
          (hvalue (Function.update I b c)) (norm_nonneg _) hB
      _ = L * S := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          L, mul_assoc]
  have hcoord (a : Fin l) : ‖D (EuclideanSpace.single a 1)‖ ≤ F * (S + T) := by
    let v : Vec l := EuclideanSpace.single a 1
    let J : Fin (j + 1) → Fin l := Fin.cons a I
    have hv : ‖v‖ = 1 := by
      simpa only [v, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin l) ℝ).orthonormal.norm_eq_one a
    have hrec : V J = P p (D v) - R a :=
      linkChartJet_cons_eq x u.val p j a I
    have hsolve : P p (D v) = V J + R a :=
      (congrArg (fun z : Vec d => z + R a) hrec).trans (sub_add_cancel _ _) |>.symm
    have hproj : ‖P p (D v)‖ ≤ T + L * S := by
      rw [hsolve]
      exact (norm_add_le _ _).trans (add_le_add (hnext J) (hcorr a))
    change ‖D v‖ ≤ F * (S + T)
    calc
      ‖D v‖ ≤ ‖P p (D v)‖ + ‖fderiv ℝ P p‖ * ‖W I p‖ * ‖v‖ :=
        norm_fderiv_le_projected_add_of_eventually_fixed
          ((hPcont p (hKs hp)).differentiableAt (by norm_num)) hW hfixed v
      _ ≤ T + L * S + M * S := by
        rw [hv, mul_one]
        exact add_le_add hproj (mul_le_mul hDp (hvalue I) (norm_nonneg _) hM)
      _ ≤ 1 * (S + T) + L * (S + T) + M * (S + T) := by
        have hTS : T ≤ S + T := le_add_of_nonneg_left hS
        have hST : S ≤ S + T := le_add_of_nonneg_right hT
        rw [one_mul]
        exact add_le_add (add_le_add hTS (mul_le_mul_of_nonneg_left hST hL))
          (mul_le_mul_of_nonneg_left hST hM)
      _ = F * (S + T) := by simp only [F, add_mul]
  change ‖D‖ ≤ C * (S + T)
  calc
    ‖D‖ ≤ (l : ℝ) * (F * (S + T)) :=
      coordinateJet_opNorm_le D (mul_nonneg hF (add_nonneg hS hT)) hcoord
    _ = C * (S + T) := (mul_assoc _ _ _).symm

end

end Schauder
