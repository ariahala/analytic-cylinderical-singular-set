import Schauder.Geometry.Link.Jets.LinkCompactAllOrderJetComparison
import Schauder.Geometry.Sphere.Sobolev.HmTangentProjectionCLM
import Schauder.Geometry.Sphere.Sobolev.HmCompactTangentJetL2

/-! Ordinary derivatives and covariant tangent jets on compact sphere charts. -/

namespace Schauder

open Set Filter
open scoped BigOperators ContDiff Topology InnerProductSpace

open private Schauder.ChartJetBound Schauder.ChartJetBound.mk
  Schauder.ChartJetBound.mono Schauder.ChartJetBound.congr
  Schauder.ChartJetBound.add Schauder.ChartJetBound.sub Schauder.ChartJetBound.sum
  Schauder.ChartJetBound.bilinear Schauder.ChartJetBound.chartPartial
  Schauder.ChartJetBound.of_chartPartial Schauder.ChartJetBound.bounded Schauder.smooth_chartPartial
  from Schauder.Geometry.Link.Jets.LinkCompactAllOrderJetComparison
open private Schauder.exists_norm_hmChartJet_le_frameNorm_on_compact
  from Schauder.Geometry.Sphere.Sobolev.HmCompactTangentJetL2
open private Schauder.continuousAt_projectedChartCoeff_secondFrame
  from Schauder.Geometry.Link.Jets.LinkCompactSecondFrameJetUpperBound

noncomputable section

/-- Tangent fields smooth in every chart of the sphere atlas. -/
def SmoothHmTangentSection (A : LinkAtlas 2 hmSphere) :=
  {u : hmSphere → Vec 3 // (∀ θ, ⟪u θ, θ.val⟫_ℝ = 0) ∧
    ∀ (i : Fin A.count) (m : ℕ),
      ContDiffOn ℝ m (fun p => u ((A.param i) p)) (A.param i).source}

/-- Sum of the norms of ordinary ambient derivatives through the given order. -/
def hmChartOrdinaryDerivativeSum (A : LinkAtlas 2 hmSphere) (i : Fin A.count)
    (m : ℕ) (u : SmoothHmTangentSection A) (p : Vec 2) : ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    ‖iteratedFDeriv ℝ j (fun q => u.val (A.param i q)) p‖

/-- Sum of the norms of all covariant coordinate components through the given order. -/
def hmChartCovariantDerivativeSum (A : LinkAtlas 2 hmSphere) (i : Fin A.count)
    (m : ℕ) (u : SmoothHmTangentSection A) (p : Vec 2) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), ∑ I : Fin j → Fin 2,
    ‖hmChartJet (A.param i) u.val j p I‖

private theorem ordinaryDerivativeSum_nonneg (A : LinkAtlas 2 hmSphere) (i : Fin A.count)
    (m : ℕ) (u : SmoothHmTangentSection A) (p : Vec 2) :
    0 ≤ hmChartOrdinaryDerivativeSum A i m u p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

private theorem covariantDerivativeSum_nonneg (A : LinkAtlas 2 hmSphere) (i : Fin A.count)
    (m : ℕ) (u : SmoothHmTangentSection A) (p : Vec 2) :
    0 ≤ hmChartCovariantDerivativeSum A i m u p :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

private theorem smooth_projection (A : LinkAtlas 2 hmSphere) (i : Fin A.count) :
    ContDiffOn ℝ ∞ (fun p => hmTangentProjectionCLM (A.param i p))
      (A.param i).source := by
  exact contDiffOn_infty.mpr fun n p hp =>
    (contDiffAt_hmTangentProjectionCLM A hp n).contDiffWithinAt

private theorem covariantJetDerivativeControl (A : LinkAtlas 2 hmSphere)
    (i : Fin A.count) (m : ℕ)
    {K : Set (Vec 2)} (hK : IsCompact K) (hKS : K ⊆ (A.param i).source)
    (j : ℕ) (hj : j ≤ m) (I : Fin j → Fin 2) :
    Schauder.ChartJetBound (A.param i).source K (hmChartOrdinaryDerivativeSum A i m)
      (m - j) (fun u p => hmChartJet (A.param i) u.val j p I) := by
  let x := A.param i
  let P (p : Vec 2) : Vec 3 →L[ℝ] Vec 3 := hmTangentProjectionCLM (x p)
  let W (j : ℕ) (I : Fin j → Fin 2) (u : SmoothHmTangentSection A) (p : Vec 2) :=
    hmChartJet x u.val j p I
  have hS := x.open_source
  have hw := ordinaryDerivativeSum_nonneg A i m
  have hP : ContDiffOn ℝ ∞ P x.source := smooth_projection A i
  have hΓ (a b c : Fin 2) : ContDiffOn ℝ ∞ (fun p => linkChristoffel x p a b c) x.source :=
    contDiffOn_infty.mpr fun n => A.contDiffOn_linkChristoffel i a b c n
  change Schauder.ChartJetBound x.source K (hmChartOrdinaryDerivativeSum A i m) (m - j) (W j I)
  induction j with
  | zero =>
    change Schauder.ChartJetBound x.source K (hmChartOrdinaryDerivativeSum A i m) m
      (fun u p => u.val (x p))
    refine Schauder.ChartJetBound.mk (fun u => contDiffOn_infty.mpr (u.property.2 i))
      ⟨1, zero_le_one, ?_⟩
    intro u p hp n hn
    rw [one_mul]
    exact Finset.single_le_sum (fun k _ => norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  | succ j ih =>
    let J (b : Fin j) := I b.succ
    have hbase (J' : Fin j → Fin 2) := ih (by omega) J'
    have hsub : m - j = m - (j + 1) + 1 := by omega
    have hd (J' : Fin j → Fin 2) := hbase J'
    have hdJ := hd J
    rw [hsub] at hdJ
    have hDiff := Schauder.ChartJetBound.chartPartial hdJ hS hKS (I 0)
    have hProj := Schauder.ChartJetBound.bilinear hDiff hP
      (ContinuousLinearMap.apply ℝ (Vec 3)).flip hS hK hKS hw
    have hcorr (b : Fin j) (c : Fin 2) :=
      Schauder.ChartJetBound.bilinear (Schauder.ChartJetBound.mono (hbase (Function.update J b c))
        (by omega : m - (j + 1) ≤ m - j))
        (hΓ (I 0) (J b) c) (ContinuousLinearMap.lsmul ℝ ℝ) hS hK hKS hw
    have hsum := Schauder.ChartJetBound.sum
      (fun b => Schauder.ChartJetBound.sum (hcorr b) hS hKS) hS hKS
    apply Schauder.ChartJetBound.congr (Schauder.ChartJetBound.sub hProj hsum hS hKS) hS hKS
    intro u p hp
    simp only [W, hmChartJet, P, J, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.lsmul_apply,
      hmTangentProjectionCLM_apply]

/-- Ordinary derivatives control all covariant coordinate components on a compact
chart piece, with one constant for all smooth sections and points of that piece. -/
theorem LinkAtlas.exists_hmChartCovariantDerivativeSum_le_on_compact
    (A : LinkAtlas 2 hmSphere)
    (i : Fin A.count) (m : ℕ) {K : Set (Vec 2)} (hK : IsCompact K)
    (hKS : K ⊆ (A.param i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u p, p ∈ K →
      hmChartCovariantDerivativeSum A i m u p ≤
        C * hmChartOrdinaryDerivativeSum A i m u p := by
  have h (j : Fin (m + 1)) (I : Fin j.val → Fin 2) :=
    Schauder.ChartJetBound.bounded
      (covariantJetDerivativeControl A i m hK hKS j.val (Nat.le_of_lt_succ j.isLt) I)
  choose C hC hbound using h
  refine ⟨∑ j, ∑ I, C j I, Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun I _ => hC j I, ?_⟩
  intro u p hp
  unfold hmChartCovariantDerivativeSum
  rw [← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun I _ => ?_
  simpa only [norm_iteratedFDeriv_zero] using hbound j I u p hp 0 (Nat.zero_le _)


/-- Differentiate a covariant coordinate component in the ambient space.
The normal part of the derivative is the derivative of the tangent
projection applied to the component. -/
private theorem chartPartial_hmChartJet_eq
    (A : LinkAtlas 2 hmSphere)
    (u : SmoothHmTangentSection A) (i : Fin A.count) (j : ℕ) (I : Fin j → Fin 2)
    (a : Fin 2) {p : Vec 2} (hp : p ∈ (A.param i).source) :
    let x := A.param i
    let P (q : Vec 2) := hmTangentProjectionCLM (x q)
    chartPartial a (fun q => hmChartJet x u.val j q I) p =
      (hmChartJet x u.val (j + 1) p (Fin.cons a I) +
        ∑ b : Fin j, ∑ c : Fin 2, linkChristoffel x p a (I b) c •
          hmChartJet x u.val j p (Function.update I b c)) +
      (chartPartial a P p) (hmChartJet x u.val j p I) := by
  intro x P
  let W (q : Vec 2) := hmChartJet x u.val j q I
  let v := EuclideanSpace.single a (1 : ℝ)
  have hP : DifferentiableAt ℝ P p :=
    (contDiffAt_hmTangentProjectionCLM A hp 1).differentiableAt (by norm_num)
  have hW : DifferentiableAt ℝ W p :=
    ((A.contDiffOn_hmChartJet u.val u.property.2 i j 1 I).contDiffAt
      (x.open_source.mem_nhds hp)).differentiableAt (by norm_num)
  have hfixed : (fun q => P q (W q)) = W := funext fun q =>
    hmTangentProjectionCLM_hmChartJet x u.val u.property.1 j q I
  have hS := (hP.hasFDerivAt.clm_apply hW.hasFDerivAt).fderiv
  rw [hfixed] at hS
  have hsplit : chartPartial a W p =
        P p (chartPartial a W p) + (chartPartial a P p) (W p) := by
    have hev := congrArg (fun T : Vec 2 →L[ℝ] Vec 3 => T v) hS
    simpa only [chartPartial, v, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply] using hev
  have hrec : hmChartJet x u.val (j + 1) p (Fin.cons a I) =
      P p (chartPartial a W p) - ∑ b : Fin j, ∑ c : Fin 2,
        linkChristoffel x p a (I b) c • hmChartJet x u.val j p (Function.update I b c) := by
    simp only [hmChartJet, Fin.cons_zero, Fin.cons_succ, W, P,
      hmTangentProjectionCLM_apply]
  change chartPartial a W p = _
  rw [hsplit, hrec, sub_add_cancel]

private theorem ordinaryJetDerivativeControl (A : LinkAtlas 2 hmSphere)
    (i : Fin A.count) (m : ℕ)
    {K : Set (Vec 2)} (hK : IsCompact K) (hKS : K ⊆ (A.param i).source)
    (r j : ℕ) (hj : j + r ≤ m) (I : Fin j → Fin 2) :
    Schauder.ChartJetBound (A.param i).source K (hmChartCovariantDerivativeSum A i m)
      r (fun u p => hmChartJet (A.param i) u.val j p I) := by
  let x := A.param i
  let P (p : Vec 2) : Vec 3 →L[ℝ] Vec 3 := hmTangentProjectionCLM (x p)
  let W (j : ℕ) (I : Fin j → Fin 2) (u : SmoothHmTangentSection A) (p : Vec 2) :=
    hmChartJet x u.val j p I
  let w := hmChartCovariantDerivativeSum A i m
  have hS := x.open_source
  have hw := covariantDerivativeSum_nonneg A i m
  have hP : ContDiffOn ℝ ∞ P x.source := smooth_projection A i
  have hΓ (a b c : Fin 2) : ContDiffOn ℝ ∞ (fun p => linkChristoffel x p a b c) x.source :=
    contDiffOn_infty.mpr fun n => A.contDiffOn_linkChristoffel i a b c n
  have hbase (j : ℕ) (hjm : j ≤ m) (I : Fin j → Fin 2) :
      Schauder.ChartJetBound x.source K w 0 (W j I) := by
    refine Schauder.ChartJetBound.mk
      (fun u => contDiffOn_infty.mpr (fun a => A.contDiffOn_hmChartJet u.val u.property.2 i j a I))
      ⟨1, zero_le_one, ?_⟩
    intro u p hp n hn
    have hzero : n = 0 := Nat.eq_zero_of_le_zero hn
    subst n
    rw [one_mul, norm_iteratedFDeriv_zero]
    refine (Finset.single_le_sum (fun J _ => norm_nonneg (W j J u p))
      (Finset.mem_univ I)).trans ?_
    exact Finset.single_le_sum (fun k _ =>
      Finset.sum_nonneg fun J _ => norm_nonneg (W k J u p))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hjm))
  change Schauder.ChartJetBound x.source K w r (W j I)
  induction r generalizing j with
  | zero => exact hbase j (by omega) I
  | succ r ih =>
    refine Schauder.ChartJetBound.of_chartPartial (hbase j (by omega) I) (fun a => ?_) hS hKS hw
    have hnext := ih (j + 1) (by omega) (Fin.cons a I)
    have hcorr (b : Fin j) (c : Fin 2) :=
      Schauder.ChartJetBound.bilinear (ih j (by omega) (Function.update I b c))
        (hΓ a (I b) c) (ContinuousLinearMap.lsmul ℝ ℝ) hS hK hKS hw
    have hsum := Schauder.ChartJetBound.sum
      (fun b => Schauder.ChartJetBound.sum (hcorr b) hS hKS) hS hKS
    have hlow := Schauder.ChartJetBound.bilinear (ih j (by omega) I)
      (Schauder.smooth_chartPartial hS hP a)
      (ContinuousLinearMap.apply ℝ (Vec 3)).flip hS hK hKS hw
    apply Schauder.ChartJetBound.congr
      (Schauder.ChartJetBound.add (Schauder.ChartJetBound.add hnext hsum hS hKS) hlow hS hKS)
      hS hKS
    intro u p hp
    exact chartPartial_hmChartJet_eq A u i j I a hp

/-- Covariant coordinate components through order `m` control the ordinary
ambient derivatives through order `m` on a compact chart piece. -/
theorem LinkAtlas.exists_hmChartOrdinaryDerivativeSum_le_on_compact
    (A : LinkAtlas 2 hmSphere)
    (i : Fin A.count) (m : ℕ) {K : Set (Vec 2)} (hK : IsCompact K)
    (hKS : K ⊆ (A.param i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u p, p ∈ K →
      hmChartOrdinaryDerivativeSum A i m u p ≤
        C * hmChartCovariantDerivativeSum A i m u p := by
  have h := Schauder.ChartJetBound.bounded
    (ordinaryJetDerivativeControl A i m hK hKS m 0 (by omega) Fin.elim0)
  obtain ⟨C, hC, hbound⟩ := h
  refine ⟨(m + 1 : ℝ) * C, by positivity, ?_⟩
  intro u p hp
  unfold hmChartOrdinaryDerivativeSum
  calc
    _ ≤ ∑ _ ∈ Finset.range (m + 1), C * hmChartCovariantDerivativeSum A i m u p :=
      Finset.sum_le_sum fun r hr =>
        hbound u p hp r (Nat.le_of_lt_succ (Finset.mem_range.mp hr))
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one, mul_assoc]

/-- On a compact chart piece, the ordinary and covariant jet norms are
equivalent, uniformly over all smooth tangent sections. -/
theorem LinkAtlas.exists_hmChartJet_norm_comparison_on_compact
    (A : LinkAtlas 2 hmSphere)
    (i : Fin A.count) (m : ℕ) {K : Set (Vec 2)} (hK : IsCompact K)
    (hKS : K ⊆ (A.param i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u p, p ∈ K →
      (hmChartCovariantDerivativeSum A i m u p ≤
        C * hmChartOrdinaryDerivativeSum A i m u p) ∧
      (hmChartOrdinaryDerivativeSum A i m u p ≤
        C * hmChartCovariantDerivativeSum A i m u p) := by
  obtain ⟨C, hC, hforward⟩ := A.exists_hmChartCovariantDerivativeSum_le_on_compact i m hK hKS
  obtain ⟨D, _, hreverse⟩ := A.exists_hmChartOrdinaryDerivativeSum_le_on_compact i m hK hKS
  refine ⟨max C D, hC.trans (le_max_left _ _), fun u p hp => ⟨?_, ?_⟩⟩
  · exact (hforward u p hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (ordinaryDerivativeSum_nonneg A i m u p))
  · exact (hreverse u p hp).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (covariantDerivativeSum_nonneg A i m u p))


/-- The sum of squared norms of the ordinary derivatives evaluated at
tuples of coordinate unit vectors, through order `m`. -/
def hmChartOrdinaryDerivativeSquareSum (A : LinkAtlas 2 hmSphere) (i : Fin A.count)
    (m : ℕ) (u : SmoothHmTangentSection A) (p : Vec 2) : ℝ :=
  ∑ j : Fin (m + 1), ∑ I : Fin j.val → Fin 2,
    ‖iteratedFDeriv ℝ j.val (fun q => u.val (A.param i q)) p
      (fun a => EuclideanSpace.single (I a) 1)‖ ^ 2

/-- The sum of squared norms of the ambient-frame covariant derivatives
through order `m`, before the chart volume factor. -/
def hmChartFrameDerivativeSquareSum (A : LinkAtlas 2 hmSphere) (i : Fin A.count)
    (m : ℕ) (u : SmoothHmTangentSection A) (p : Vec 2) : ℝ :=
  ∑ j : Fin (m + 1), ∑ a : Fin j.val → Fin 3,
    ‖hmTangentFrameJet (A.param i) u.val j.val a p‖ ^ 2

private theorem ordinarySquareSum_comparison (A : LinkAtlas 2 hmSphere) (i : Fin A.count)
    (m : ℕ) (u : SmoothHmTangentSection A) (p : Vec 2) :
    let N : ℝ := Fintype.card ((j : Fin (m + 1)) × (Fin j.val → Fin 2))
    let T := hmChartOrdinaryDerivativeSquareSum A i m u p
    let S := hmChartOrdinaryDerivativeSum A i m u p
    T ≤ N * S ^ 2 ∧ S ^ 2 ≤ N * T := by
  intro N T S
  let J := (j : Fin (m + 1)) × (Fin j.val → Fin 2)
  let f (q : Vec 2) := u.val (A.param i q)
  let v (j : J) := ‖iteratedFDeriv ℝ j.1.val f p
    (fun a => EuclideanSpace.single (j.2 a) 1)‖
  have hT : T = ∑ j : J, (v j) ^ 2 := by
    exact (Fintype.sum_sigma (fun j : J => (v j) ^ 2)).symm
  have hS : S = ∑ j : Fin (m + 1), ‖iteratedFDeriv ℝ j.val f p‖ := by
    exact (Fin.sum_univ_eq_sum_range _ _).symm
  constructor
  · rw [hT]
    have hbound (j : J) : v j ≤ S := by
      have hprod : (∏ a : Fin j.1.val, ‖(EuclideanSpace.single (j.2 a) 1 : Vec 2)‖) = 1 := by
        have hnorm (a : Fin j.1.val) : ‖(EuclideanSpace.single (j.2 a) 1 : Vec 2)‖ = 1 := by
          simpa only [EuclideanSpace.basisFun_apply] using
            (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one (j.2 a)
        simp only [hnorm, Finset.prod_const_one]
      have h := (iteratedFDeriv ℝ j.1.val f p).le_opNorm
        (fun a => EuclideanSpace.single (j.2 a) 1)
      rw [hprod, mul_one] at h
      exact h.trans (Finset.single_le_sum (fun k _ => norm_nonneg _)
        (Finset.mem_range.mpr j.1.isLt))
    calc
      _ ≤ ∑ _j : J, S ^ 2 :=
        Finset.sum_le_sum fun j _ => (sq_le_sq₀ (norm_nonneg _)
          (ordinaryDerivativeSum_nonneg A i m u p)).2 (hbound j)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N, J]
  · rw [hT]
    have hsum : S ≤ ∑ j : J, v j := by
      rw [hS, Fintype.sum_sigma]
      refine Finset.sum_le_sum fun j _ => ?_
      exact (iteratedFDeriv ℝ j.val f p).norm_le_sum_single
    refine ((sq_le_sq₀ (ordinaryDerivativeSum_nonneg A i m u p)
      (Finset.sum_nonneg fun j _ => norm_nonneg _)).2 hsum).trans ?_
    simpa only [Finset.card_univ, N, J] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset J)) (f := v))

private theorem LinkAtlas.exists_norm_hmTangentFrameJet_le_sum_chartJet_on_compact
    (A : LinkAtlas 2 hmSphere)
    (i : Fin A.count) (K : Set (Vec 2)) (hK : IsCompact K)
    (hKsource : K ⊆ (A.param i).source) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : SmoothHmTangentSection A) (p : Vec 2), p ∈ K →
        ∀ a : Fin j → Fin 3,
          ‖hmTangentFrameJet (A.param i) u.val j a p‖ ≤
            C * ∑ I : Fin j → Fin 2, ‖hmChartJet (A.param i) u.val j p I‖ := by
  classical
  let x := A.param i
  have hentry (e : Fin 2 × Fin 3) :
      ∃ c : ℝ, 0 ≤ c ∧ ∀ p ∈ K, ‖projectedChartCoeff x p e.1 e.2‖ ≤ c := by
    let g (p : Vec 2) : ℝ := ‖projectedChartCoeff x p e.1 e.2‖
    have hg : ContinuousOn g K := fun p hp =>
      (Schauder.continuousAt_projectedChartCoeff_secondFrame A i
        (hKsource hp) e.1 e.2).norm.continuousWithinAt
    obtain ⟨b, hb⟩ := (hK.image_of_continuousOn hg).bddAbove
    refine ⟨max b 0, le_max_right _ _, ?_⟩
    intro p hp
    exact (hb (show g p ∈ g '' K from ⟨p, hp, rfl⟩)).trans (le_max_left _ _)
  choose c hc hcb using hentry
  have hbound : ∃ B : ℝ, 1 ≤ B ∧
      ∀ p ∈ K, ∀ (b : Fin 2) (a : Fin 3), ‖projectedChartCoeff x p b a‖ ≤ B := by
    by_cases h : Nonempty (Fin 2 × Fin 3)
    · let S : ℝ := ∑ e : Fin 2 × Fin 3, c e
      have hS : 0 ≤ S := Finset.sum_nonneg fun e _ => hc e
      refine ⟨1 + S, le_add_of_nonneg_right hS, ?_⟩
      intro p hp b a
      calc
        _ ≤ c (b, a) := hcb (b, a) p hp
        _ ≤ S := Finset.single_le_sum (fun e _ => hc e) (Finset.mem_univ (b, a))
        _ ≤ 1 + S := le_add_of_nonneg_left zero_le_one
    · refine ⟨1, le_rfl, ?_⟩
      intro p hp b a
      exact (h ⟨(b, a)⟩).elim
  obtain ⟨B, hB, hcoeff⟩ := hbound
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  refine ⟨B ^ j, pow_nonneg hB0 _, ?_⟩
  intro u p hp a
  have hprod (I : Fin j → Fin 2) :
      (∏ b : Fin j, ‖projectedChartCoeff x p (I b) (a b)‖) ≤ B ^ j := by
    have h (s : Finset (Fin j)) :
        (∏ b ∈ s, ‖projectedChartCoeff x p (I b) (a b)‖) ≤ ∏ _ ∈ s, B := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty, le_rfl]
      | insert b s hb ih =>
        simp only [Finset.prod_insert hb]
        exact mul_le_mul (hcoeff p hp (I b) (a b)) ih
          (Finset.prod_nonneg fun c _ => norm_nonneg (projectedChartCoeff x p (I c) (a c))) hB0
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h Finset.univ
  change ‖∑ I : Fin j → Fin 2,
      (∏ b : Fin j, projectedChartCoeff x p (I b) (a b)) •
        hmChartJet x u.val j p I‖ ≤
    B ^ j * ∑ I : Fin j → Fin 2, ‖hmChartJet x u.val j p I‖
  calc
    _ ≤ ∑ I : Fin j → Fin 2,
        ‖(∏ b : Fin j, projectedChartCoeff x p (I b) (a b)) •
          hmChartJet x u.val j p I‖ := norm_sum_le _ _
    _ ≤ ∑ I : Fin j → Fin 2, B ^ j * ‖hmChartJet x u.val j p I‖ := by
      refine Finset.sum_le_sum fun I _ => ?_
      rw [norm_smul, norm_prod]
      exact mul_le_mul_of_nonneg_right (hprod I) (norm_nonneg _)
    _ = _ := by rw [Finset.mul_sum]


set_option maxHeartbeats 800000 in
private theorem covariantSquareSum_comparison (A : LinkAtlas 2 hmSphere)
    (i : Fin A.count) (m : ℕ) {K : Set (Vec 2)} (hK : IsCompact K)
    (hKS : K ⊆ (A.param i).source) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u p, p ∈ K →
      let T := hmChartFrameDerivativeSquareSum A i m u p
      let S := hmChartCovariantDerivativeSum A i m u p
      T ≤ B * S ^ 2 ∧ S ^ 2 ≤ B * T := by
  have h₁ (j : Fin (m + 1)) := A.exists_norm_hmTangentFrameJet_le_sum_chartJet_on_compact i K hK hKS j.val
  have h₂ (j : Fin (m + 1)) := Schauder.exists_norm_hmChartJet_le_frameNorm_on_compact A i j.val K hK hKS
  choose b hb hbnd using h₁
  choose c hc hcnd using h₂
  let B : ℝ := ∑ j : Fin (m + 1), ∑ _a : Fin j.val → Fin 3, b j ^ 2
  let C : ℝ := ∑ j : Fin (m + 1), ∑ _I : Fin j.val → Fin 2, c j
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun _ _ => hc j
  refine ⟨max B (C ^ 2), hB.trans (le_max_left _ _), ?_⟩
  intro u p hp T S
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS : 0 ≤ S := covariantDerivativeSum_nonneg A i m u p
  constructor
  · have hsum (j : Fin (m + 1)) :
        (∑ I : Fin j.val → Fin 2, ‖hmChartJet (A.param i) u.val j.val p I‖) ≤ S :=
      Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_range.mpr j.isLt)
    have hbnd' (j : Fin (m + 1)) (a : Fin j.val → Fin 3) :
        ‖hmTangentFrameJet (A.param i) u.val j.val a p‖ ≤ b j * S :=
      (hbnd j u p hp a).trans (mul_le_mul_of_nonneg_left (hsum j) (hb j))
    calc
      T ≤ ∑ j : Fin (m + 1), ∑ _a : Fin j.val → Fin 3, b j ^ 2 * S ^ 2 := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => ?_
        rw [← mul_pow]
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hb j) hS)).2 (hbnd' j a)
      _ = B * S ^ 2 := by simp_rw [B, Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · have hsum (j : Fin (m + 1)) :
        (∑ a : Fin j.val → Fin 3, ‖hmTangentFrameJet (A.param i) u.val j.val a p‖ ^ 2) ≤ T :=
      Finset.single_le_sum
        (f := fun k : Fin (m + 1) => ∑ a : Fin k.val → Fin 3,
          ‖hmTangentFrameJet (A.param i) u.val k.val a p‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have hbound (j : Fin (m + 1)) (I : Fin j.val → Fin 2) :
        ‖hmChartJet (A.param i) u.val j.val p I‖ ≤ c j * Real.sqrt T :=
      (hcnd j u.val p hp I).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hsum j)) (hc j))
    have hsum_bound : S ≤ C * Real.sqrt T := by
      unfold S hmChartCovariantDerivativeSum
      rw [← Fin.sum_univ_eq_sum_range]
      calc
        _ ≤ ∑ j : Fin (m + 1), ∑ _I : Fin j.val → Fin 2, c j * Real.sqrt T :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun I _ => hbound j I
        _ = _ := by simp_rw [C, Finset.sum_mul]
    calc
      S ^ 2 ≤ (C * Real.sqrt T) ^ 2 :=
        (sq_le_sq₀ hS (mul_nonneg hC (Real.sqrt_nonneg _))).2 hsum_bound
      _ = C ^ 2 * T := by rw [mul_pow, Real.sq_sqrt hT]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hT

/-- At any order, the squared ordinary-coordinate and ambient-frame
covariant jet norms are comparable on a compact chart piece. -/
theorem LinkAtlas.exists_hmChartJet_squareNorm_comparison_on_compact
    (A : LinkAtlas 2 hmSphere)
    (i : Fin A.count) (m : ℕ) {K : Set (Vec 2)} (hK : IsCompact K)
    (hKS : K ⊆ (A.param i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u p, p ∈ K →
      let T := hmChartOrdinaryDerivativeSquareSum A i m u p
      let S := hmChartFrameDerivativeSquareSum A i m u p
      T ≤ C * S ∧ S ≤ C * T := by
  obtain ⟨C, hC, hbound⟩ := A.exists_hmChartJet_norm_comparison_on_compact i m hK hKS
  obtain ⟨B, hB, hBnd⟩ := covariantSquareSum_comparison A i m hK hKS
  let N : ℝ := Fintype.card ((j : Fin (m + 1)) × (Fin j.val → Fin 2))
  have hN : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨N * C ^ 2 * B, by positivity, ?_⟩
  intro u p hp T S
  let O := hmChartOrdinaryDerivativeSum A i m u p
  let V := hmChartCovariantDerivativeSum A i m u p
  have hO : 0 ≤ O := ordinaryDerivativeSum_nonneg A i m u p
  have hV : 0 ≤ V := covariantDerivativeSum_nonneg A i m u p
  obtain ⟨hT₁, hT₂⟩ := ordinarySquareSum_comparison A i m u p
  obtain ⟨hS₁, hS₂⟩ := hBnd u p hp
  obtain ⟨hV₁, hO₁⟩ := hbound u p hp
  have hsqV : V ^ 2 ≤ C ^ 2 * O ^ 2 := by
    rw [← mul_pow]
    exact (sq_le_sq₀ hV (mul_nonneg hC hO)).2 hV₁
  have hsqO : O ^ 2 ≤ C ^ 2 * V ^ 2 := by
    rw [← mul_pow]
    exact (sq_le_sq₀ hO (mul_nonneg hC hV)).2 hO₁
  constructor
  · calc
      T ≤ N * O ^ 2 := hT₁
      _ ≤ N * (C ^ 2 * V ^ 2) := mul_le_mul_of_nonneg_left hsqO hN
      _ ≤ N * (C ^ 2 * (B * S)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS₂ (sq_nonneg _)) hN
      _ = _ := by ring
  · calc
      S ≤ B * V ^ 2 := hS₁
      _ ≤ B * (C ^ 2 * O ^ 2) := mul_le_mul_of_nonneg_left hsqV hB
      _ ≤ B * (C ^ 2 * (N * T)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT₂ (sq_nonneg _)) hB
      _ = _ := by ring


end

end Schauder
