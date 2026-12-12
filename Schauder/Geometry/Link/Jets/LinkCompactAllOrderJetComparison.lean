import Schauder.Geometry.Link.Jets.LinkCompactCoordinateJetDerivativeRecovery
import Schauder.Geometry.Link.Jets.LinkCompactChartJetFrameBound
import Schauder.Geometry.Link.Jets.LinkCompactFrameJetCoordinateBound
import TauCeti.Analysis.Calculus.CoordinateDeriv
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-! Pointwise comparison of ordinary derivatives and covariant chart jets. -/

namespace Schauder

open Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

variable {E F G H U : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The induction invariant for a smooth family on a chart. Its derivatives
through order `m` are uniformly dominated by `weight` on the compact piece. -/
private structure ChartJetBound (S K : Set E) (weight : U → E → ℝ) (m : ℕ)
    (f : U → E → F) : Prop where
  smooth : ∀ u, ContDiffOn ℝ ∞ (f u) S
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ u p, p ∈ K → ∀ n ≤ m,
    ‖iteratedFDeriv ℝ n (f u) p‖ ≤ C * weight u p

private theorem ChartJetBound.mono {S K : Set E} {w : U → E → ℝ}
    {f : U → E → F} {m n : ℕ} (h : ChartJetBound S K w m f) (hmn : n ≤ m) :
    ChartJetBound S K w n f := by
  obtain ⟨C, hC, hbound⟩ := h.bounded
  exact ⟨h.smooth, C, hC, fun u p hp k hk => hbound u p hp k (hk.trans hmn)⟩

private theorem ChartJetBound.congr {S K : Set E} {w : U → E → ℝ}
    {f g : U → E → F} {m : ℕ} (h : ChartJetBound S K w m f)
    (hS : IsOpen S) (hKS : K ⊆ S) (heq : ∀ u, EqOn (g u) (f u) S) :
    ChartJetBound S K w m g := by
  obtain ⟨C, hC, hbound⟩ := h.bounded
  refine ⟨fun u => (h.smooth u).congr (heq u), C, hC, ?_⟩
  intro u p hp n hn
  have hloc : g u =ᶠ[𝓝 p] f u :=
    Filter.eventually_of_mem (hS.mem_nhds (hKS hp)) (fun _ hx => heq u hx)
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hloc n).eq_of_nhds]
  exact hbound u p hp n hn

private theorem ChartJetBound.add {S K : Set E} {w : U → E → ℝ}
    {f g : U → E → F} {m : ℕ} (h : ChartJetBound S K w m f)
    (hg : ChartJetBound S K w m g) (hS : IsOpen S) (hKS : K ⊆ S) :
    ChartJetBound S K w m (fun u p => f u p + g u p) := by
  obtain ⟨C, hC, hbound⟩ := h.bounded
  obtain ⟨D, hD, hbound'⟩ := hg.bounded
  refine ⟨fun u => (h.smooth u).add (hg.smooth u), C + D, add_nonneg hC hD, ?_⟩
  intro u p hp n hn
  have hnear := hS.mem_nhds (hKS hp)
  have hfN := ((contDiffOn_infty.mp (h.smooth u)) n).contDiffAt hnear
  have hgN := ((contDiffOn_infty.mp (hg.smooth u)) n).contDiffAt hnear
  change ‖iteratedFDeriv ℝ n (f u + g u) p‖ ≤ (C + D) * w u p
  rw [iteratedFDeriv_add_apply hfN hgN]
  exact (norm_add_le _ _).trans <| by
    rw [add_mul]
    exact add_le_add (hbound u p hp n hn) (hbound' u p hp n hn)

private theorem ChartJetBound.sub {S K : Set E} {w : U → E → ℝ}
    {f g : U → E → F} {m : ℕ} (h : ChartJetBound S K w m f)
    (hg : ChartJetBound S K w m g) (hS : IsOpen S) (hKS : K ⊆ S) :
    ChartJetBound S K w m (fun u p => f u p - g u p) := by
  obtain ⟨C, hC, hbound⟩ := h.bounded
  obtain ⟨D, hD, hbound'⟩ := hg.bounded
  refine ⟨fun u => (h.smooth u).sub (hg.smooth u), C + D, add_nonneg hC hD, ?_⟩
  intro u p hp n hn
  have hnear := hS.mem_nhds (hKS hp)
  have hfN := ((contDiffOn_infty.mp (h.smooth u)) n).contDiffAt hnear
  have hgN := ((contDiffOn_infty.mp (hg.smooth u)) n).contDiffAt hnear
  change ‖iteratedFDeriv ℝ n (f u - g u) p‖ ≤ (C + D) * w u p
  rw [iteratedFDeriv_sub_apply hfN hgN]
  exact (norm_sub_le _ _).trans <| by
    rw [add_mul]
    exact add_le_add (hbound u p hp n hn) (hbound' u p hp n hn)

private theorem ChartJetBound.sum {ι : Type*} [Fintype ι]
    {S K : Set E} {w : U → E → ℝ} {f : ι → U → E → F} {m : ℕ}
    (h : ∀ i, ChartJetBound S K w m (f i)) (hS : IsOpen S) (hKS : K ⊆ S) :
    ChartJetBound S K w m (fun u p => ∑ i, f i u p) := by
  choose C hC hbound using fun i => (h i).bounded
  refine ⟨fun u => ContDiffOn.sum fun i _ => (h i).smooth u,
    ∑ i, C i, Finset.sum_nonneg fun i _ => hC i, ?_⟩
  intro u p hp n hn
  rw [iteratedFDeriv_fun_sum_apply (fun i _ =>
    ((contDiffOn_infty.mp ((h i).smooth u)) n).contDiffAt (hS.mem_nhds (hKS hp)))]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => hbound i u p hp n hn

private theorem ChartJetBound.bilinear {S K : Set E} {w : U → E → ℝ}
    {f : U → E → G} {c : E → F} {m : ℕ} (h : ChartJetBound S K w m f)
    (hc : ContDiffOn ℝ ∞ c S) (B : F →L[ℝ] G →L[ℝ] H)
    (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    (hw : ∀ u p, 0 ≤ w u p) :
    ChartJetBound S K w m (fun u p => B (c p) (f u p)) := by
  obtain ⟨M, hM, hbound⟩ := h.bounded
  have hcompact (j : ℕ) :
      ∃ D : ℝ, 0 ≤ D ∧ ∀ p ∈ K, ‖iteratedFDeriv ℝ j c p‖ ≤ D := by
    let g := fun p => ‖iteratedFDeriv ℝ j c p‖
    have hg : ContinuousOn g K :=
      (((contDiffOn_infty.mp hc) j).continuousOn_iteratedFDerivWithin le_rfl
        hS.uniqueDiffOn).norm.congr
          (fun p hp => congrArg norm (iteratedFDerivWithin_of_isOpen j hS hp).symm) |>.mono hKS
    obtain ⟨b, hb⟩ := (hK.image_of_continuousOn hg).bddAbove
    exact ⟨max b 0, le_max_right _ _, fun p hp => (hb ⟨p, hp, rfl⟩).trans (le_max_left _ _)⟩
  choose D hD hDb using hcompact
  let L := ∑ j ∈ Finset.range (m + 1), D j
  have hL : 0 ≤ L := Finset.sum_nonneg fun j _ => hD j
  let C : ℝ := ‖B‖ * (2 : ℝ) ^ m * L * M
  refine ⟨fun u => B.isBoundedBilinearMap.contDiff.comp_contDiffOn
    (hc.prodMk (h.smooth u)), C, by unfold C; positivity, ?_⟩
  intro u p hp n hn
  have hpS := hKS hp
  have hdiff := B.norm_iteratedFDerivWithin_le_of_bilinear
    ((contDiffOn_infty.mp hc) n) ((contDiffOn_infty.mp (h.smooth u)) n)
    hS.uniqueDiffOn hpS (n := n) le_rfl
  simp_rw [iteratedFDerivWithin_of_isOpen _ hS hpS] at hdiff
  refine hdiff.trans ?_
  calc
    _ ≤ ‖B‖ * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * L * (M * w u p) := by
      gcongr with j hj
      · exact (hDb j p hp).trans <| Finset.single_le_sum (fun k _ => hD k)
          (Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
      · exact hbound u p hp (n - j) (Nat.sub_le _ _ |>.trans hn)
    _ = ‖B‖ * ((2 : ℝ) ^ n * L * (M * w u p)) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      rfl
    _ ≤ C * w u p := by
      unfold C
      have hpows : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hn
      have h := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpows hL)
          (mul_nonneg hM (hw u p))) (norm_nonneg B)
      convert h using 1
      ring

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem smooth_chartPartial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set (Vec l)} (hS : IsOpen S) {f : Vec l → F} (hf : ContDiffOn ℝ ∞ f S)
    (a : Fin l) : ContDiffOn ℝ ∞ (chartPartial a f) S := by
  rw [contDiffOn_infty]
  intro n
  exact (((contDiffOn_infty.mp hf) (n + 1)).fderiv_of_isOpen hS
    (by exact_mod_cast le_rfl)).clm_apply contDiffOn_const

private theorem ChartJetBound.chartPartial {S K : Set (Vec l)} {w : U → Vec l → ℝ}
    {f : U → Vec l → F} {m : ℕ} (h : ChartJetBound S K w (m + 1) f)
    (hS : IsOpen S) (hKS : K ⊆ S) (a : Fin l) :
    ChartJetBound S K w m (fun u => Schauder.chartPartial a (f u)) := by
  obtain ⟨C, hC, hb⟩ := h.bounded
  refine ⟨fun u => smooth_chartPartial hS (h.smooth u) a, C, hC, ?_⟩
  intro u p hp n hn
  let e := EuclideanSpace.single a (1 : ℝ)
  have he : ‖e‖ = 1 := by
    simpa only [e, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin l) ℝ).orthonormal.norm_eq_one a
  have hf := ((contDiffOn_infty.mp (h.smooth u)) (n + 1)).contDiffAt
    (hS.mem_nhds (hKS hp))
  have hD : ContDiffAt ℝ n (fderiv ℝ (f u)) p :=
    hf.fderiv_right (by exact_mod_cast le_rfl)
  unfold Schauder.chartPartial
  refine (norm_iteratedFDeriv_clm_apply_const (c := e) hD le_rfl).trans ?_
  rw [he, one_mul, norm_iteratedFDeriv_fderiv]
  exact hb u p hp (n + 1) (Nat.succ_le_succ hn)

set_option maxHeartbeats 1000000 in
private theorem ChartJetBound.of_chartPartial {S K : Set (Vec l)} {w : U → Vec l → ℝ}
    {f : U → Vec l → F} {m : ℕ} (hf : ChartJetBound S K w 0 f)
    (h : ∀ a : Fin l, ChartJetBound S K w m (fun u => Schauder.chartPartial a (f u)))
    (hS : IsOpen S) (hKS : K ⊆ S) (hw : ∀ u p, 0 ≤ w u p) :
    ChartJetBound S K w (m + 1) f := by
  obtain ⟨D, hD, hbase⟩ := hf.bounded
  choose C hC hb using fun a => (h a).bounded
  let B : ℝ := ∑ a, C a
  have hB : 0 ≤ B := Finset.sum_nonneg fun a _ => hC a
  refine ⟨hf.smooth, D + (l : ℝ) * B, by positivity, ?_⟩
  intro u p hp n hn
  cases n with
  | zero =>
    exact (hbase u p hp 0 le_rfl).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (hw u p))
  | succ n =>
    have hnm : n ≤ m := Nat.le_of_succ_le_succ hn
    have hpS := hKS hp
    have hDf : ContDiffOn ℝ n (fderiv ℝ (f u)) S :=
      ((contDiffOn_infty.mp (hf.smooth u)) (n + 1)).fderiv_of_isOpen hS
        (by exact_mod_cast le_rfl)
    let Df := iteratedFDeriv ℝ n (fderiv ℝ (f u)) p
    let e := EuclideanSpace.basisFun (Fin l) ℝ
    rw [← norm_iteratedFDeriv_fderiv]
    change ‖Df‖ ≤ (D + (l : ℝ) * B) * w u p
    have hpoint (v : Fin n → Vec l) (a : Fin l) :
        ‖Df v (e a)‖ ≤ (B * w u p) * ∏ j, ‖v j‖ := by
      have heq := iteratedFDerivWithin_clm_apply_const_apply hS.uniqueDiffOn hDf
        le_rfl hpS (u := EuclideanSpace.single a (1 : ℝ)) (m := v)
      simp only [iteratedFDerivWithin_of_isOpen _ hS hpS] at heq
      change (iteratedFDeriv ℝ n (Schauder.chartPartial a (f u)) p) v =
        Df v (EuclideanSpace.single a 1) at heq
      rw [show e a = EuclideanSpace.single a 1 by
        simp only [e, EuclideanSpace.basisFun_apply], ← heq]
      exact ((iteratedFDeriv ℝ n (Schauder.chartPartial a (f u)) p).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right ((hb a u p hp n hnm).trans
          (mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ a)) (hw u p))) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    have hCbound : 0 ≤ D + (l : ℝ) * B :=
      add_nonneg hD (mul_nonneg (Nat.cast_nonneg _) hB)
    refine ContinuousMultilinearMap.opNorm_le_bound (f := Df) (mul_nonneg hCbound (hw u p)) ?_
    intro v
    refine ContinuousLinearMap.opNorm_le_bound (f := Df v)
      (mul_nonneg (mul_nonneg hCbound (hw u p))
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)) ?_
    intro x
    have hx : Df v x = ∑ a, e.repr x a • Df v (e a) := by
      calc
        Df v x = Df v (∑ a, e.repr x a • e a) := by rw [e.sum_repr]
        _ = _ := by simp only [map_sum, map_smul]
    rw [hx]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin l, ‖x‖ * ((B * w u p) * ∏ j, ‖v j‖) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [norm_smul]
        exact mul_le_mul ((PiLp.norm_apply_le (e.repr x) a).trans_eq (e.repr.norm_map x))
          (hpoint v a) (norm_nonneg _) (norm_nonneg _)
      _ = ((l : ℝ) * B * w u p) * (∏ j, ‖v j‖) * ‖x‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ ((D + (l : ℝ) * B) * w u p) * (∏ j, ‖v j‖) * ‖x‖ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD) (hw u p))
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (norm_nonneg _)


/-- Sum of the norms of ordinary ambient derivatives through the given order. -/
def linkChartOrdinaryDerivativeSum (A : LinkAtlas l Γ) (i : Fin A.count)
    (m : ℕ) (u : SmoothNormalSection A) (p : Vec l) : ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    ‖iteratedFDeriv ℝ j (fun q => (u.val (A.param i q)).val) p‖

/-- Sum of the norms of all covariant coordinate components through the given order. -/
def linkChartCovariantDerivativeSum (A : LinkAtlas l Γ) (i : Fin A.count)
    (m : ℕ) (u : SmoothNormalSection A) (p : Vec l) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), ∑ I : Fin j → Fin l,
    ‖linkChartJet (A.param i) u.val j p I‖

private theorem ordinaryDerivativeSum_nonneg (A : LinkAtlas l Γ) (i : Fin A.count)
    (m : ℕ) (u : SmoothNormalSection A) (p : Vec l) :
    0 ≤ linkChartOrdinaryDerivativeSum A i m u p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

private theorem covariantDerivativeSum_nonneg (A : LinkAtlas l Γ) (i : Fin A.count)
    (m : ℕ) (u : SmoothNormalSection A) (p : Vec l) :
    0 ≤ linkChartCovariantDerivativeSum A i m u p :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

private theorem smooth_projection (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) :
    ContDiffOn ℝ ∞ (fun p => (sphericalNormalFiber Γ (A.param i p)).starProjection)
      (A.param i).source := by
  exact contDiffOn_infty.mpr fun n p hp =>
    (A.contDiffAt_sphericalNormalProjection hsphere hp n).contDiffWithinAt

private theorem covariantJetDerivativeControl (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) (m : ℕ)
    {K : Set (Vec l)} (hK : IsCompact K) (hKS : K ⊆ (A.param i).source)
    (j : ℕ) (hj : j ≤ m) (I : Fin j → Fin l) :
    ChartJetBound (A.param i).source K (linkChartOrdinaryDerivativeSum A i m)
      (m - j) (fun u p => linkChartJet (A.param i) u.val j p I) := by
  let x := A.param i
  let P (p : Vec l) : Vec d →L[ℝ] Vec d := (sphericalNormalFiber Γ (x p)).starProjection
  let W (j : ℕ) (I : Fin j → Fin l) (u : SmoothNormalSection A) (p : Vec l) :=
    linkChartJet x u.val j p I
  have hS := x.open_source
  have hw := ordinaryDerivativeSum_nonneg A i m
  have hP : ContDiffOn ℝ ∞ P x.source := smooth_projection A hsphere i
  have hΓ (a b c : Fin l) : ContDiffOn ℝ ∞ (fun p => linkChristoffel x p a b c) x.source :=
    contDiffOn_infty.mpr fun n => A.contDiffOn_linkChristoffel i a b c n
  change ChartJetBound x.source K (linkChartOrdinaryDerivativeSum A i m) (m - j) (W j I)
  induction j with
  | zero =>
    change ChartJetBound x.source K (linkChartOrdinaryDerivativeSum A i m) m
      (fun u p => (u.val (x p)).val)
    refine ⟨fun u => contDiffOn_infty.mpr (u.property i), 1, zero_le_one, ?_⟩
    intro u p hp n hn
    rw [one_mul]
    exact Finset.single_le_sum (fun k _ => norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  | succ j ih =>
    let J (b : Fin j) := I b.succ
    have hbase (J' : Fin j → Fin l) := ih (by omega) J'
    have hsub : m - j = m - (j + 1) + 1 := by omega
    have hd (J' : Fin j → Fin l) := hbase J'
    have hdJ := hd J
    rw [hsub] at hdJ
    have hProj := (hdJ.chartPartial hS hKS (I 0)).bilinear hP
      (ContinuousLinearMap.apply ℝ (Vec d)).flip hS hK hKS hw
    have hcorr (b : Fin j) (c : Fin l) :=
      ((hbase (Function.update J b c)).mono (by omega : m - (j + 1) ≤ m - j)).bilinear
        (hΓ (I 0) (J b) c) (ContinuousLinearMap.lsmul ℝ ℝ) hS hK hKS hw
    have hsum := ChartJetBound.sum (fun b => ChartJetBound.sum (hcorr b) hS hKS) hS hKS
    apply (hProj.sub hsum hS hKS).congr hS hKS
    intro u p hp
    simp only [W, linkChartJet, P, J, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.lsmul_apply,
      Submodule.coe_orthogonalProjectionOnto_apply]

/-- Ordinary derivatives control all covariant coordinate components on a compact
chart piece, with one constant for all smooth sections and points of that piece. -/
theorem LinkAtlas.exists_linkChartCovariantDerivativeSum_le_on_compact
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (m : ℕ) {K : Set (Vec l)} (hK : IsCompact K)
    (hKS : K ⊆ (A.param i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u p, p ∈ K →
      linkChartCovariantDerivativeSum A i m u p ≤
        C * linkChartOrdinaryDerivativeSum A i m u p := by
  have h (j : Fin (m + 1)) (I : Fin j.val → Fin l) :=
    (covariantJetDerivativeControl A hsphere i m hK hKS j.val (Nat.le_of_lt_succ j.isLt) I).bounded
  choose C hC hbound using h
  refine ⟨∑ j, ∑ I, C j I, Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun I _ => hC j I, ?_⟩
  intro u p hp
  unfold linkChartCovariantDerivativeSum
  rw [← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun I _ => ?_
  simpa only [norm_iteratedFDeriv_zero] using hbound j I u p hp 0 (Nat.zero_le _)


/-- Differentiate a covariant coordinate component in the ambient space.
The tangential part of the derivative is the derivative of the normal
projection applied to the component. -/
private theorem chartPartial_linkChartJet_eq
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (u : SmoothNormalSection A) (i : Fin A.count) (j : ℕ) (I : Fin j → Fin l)
    (a : Fin l) {p : Vec l} (hp : p ∈ (A.param i).source) :
    let x := A.param i
    let P (q : Vec l) := (sphericalNormalFiber Γ (x q)).starProjection
    chartPartial a (fun q => linkChartJet x u.val j q I) p =
      (linkChartJet x u.val (j + 1) p (Fin.cons a I) +
        ∑ b : Fin j, ∑ c : Fin l, linkChristoffel x p a (I b) c •
          linkChartJet x u.val j p (Function.update I b c)) +
      (chartPartial a P p) (linkChartJet x u.val j p I) := by
  intro x P
  let W (q : Vec l) := linkChartJet x u.val j q I
  let v := EuclideanSpace.single a (1 : ℝ)
  have hP : DifferentiableAt ℝ P p :=
    (A.contDiffAt_sphericalNormalProjection hsphere hp 1).differentiableAt (by norm_num)
  have hW : DifferentiableAt ℝ W p :=
    ((A.contDiffOn_linkChartJet hsphere u i j I 1).contDiffAt
      (x.open_source.mem_nhds hp)).differentiableAt (by norm_num)
  have hfixed : (fun q => P q (W q)) = W := funext fun q =>
    (sphericalNormalFiber Γ (x q)).starProjection_eq_self_iff.mpr
      (linkChartJet_mem_sphericalNormalFiber x u.val q j I)
  have hS := (hP.hasFDerivAt.clm_apply hW.hasFDerivAt).fderiv
  rw [hfixed] at hS
  have hsplit : chartPartial a W p =
        P p (chartPartial a W p) + (chartPartial a P p) (W p) := by
    have hev := congrArg (fun T : Vec l →L[ℝ] Vec d => T v) hS
    simpa only [chartPartial, v, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply] using hev
  have hrec : linkChartJet x u.val (j + 1) p (Fin.cons a I) =
      P p (chartPartial a W p) - ∑ b : Fin j, ∑ c : Fin l,
        linkChristoffel x p a (I b) c • linkChartJet x u.val j p (Function.update I b c) := by
    simp only [linkChartJet, Fin.cons_zero, Fin.cons_succ, W, P,
      Submodule.coe_orthogonalProjectionOnto_apply]
  change chartPartial a W p = _
  rw [hsplit, hrec, sub_add_cancel]

private theorem ordinaryJetDerivativeControl (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) (m : ℕ)
    {K : Set (Vec l)} (hK : IsCompact K) (hKS : K ⊆ (A.param i).source)
    (r j : ℕ) (hj : j + r ≤ m) (I : Fin j → Fin l) :
    ChartJetBound (A.param i).source K (linkChartCovariantDerivativeSum A i m)
      r (fun u p => linkChartJet (A.param i) u.val j p I) := by
  let x := A.param i
  let P (p : Vec l) : Vec d →L[ℝ] Vec d := (sphericalNormalFiber Γ (x p)).starProjection
  let W (j : ℕ) (I : Fin j → Fin l) (u : SmoothNormalSection A) (p : Vec l) :=
    linkChartJet x u.val j p I
  let w := linkChartCovariantDerivativeSum A i m
  have hS := x.open_source
  have hw := covariantDerivativeSum_nonneg A i m
  have hP : ContDiffOn ℝ ∞ P x.source := smooth_projection A hsphere i
  have hΓ (a b c : Fin l) : ContDiffOn ℝ ∞ (fun p => linkChristoffel x p a b c) x.source :=
    contDiffOn_infty.mpr fun n => A.contDiffOn_linkChristoffel i a b c n
  have hbase (j : ℕ) (hjm : j ≤ m) (I : Fin j → Fin l) :
      ChartJetBound x.source K w 0 (W j I) := by
    refine ⟨fun u => contDiffOn_infty.mpr (A.contDiffOn_linkChartJet hsphere u i j I),
      1, zero_le_one, ?_⟩
    intro u p hp n hn
    have hzero : n = 0 := Nat.eq_zero_of_le_zero hn
    subst n
    rw [one_mul, norm_iteratedFDeriv_zero]
    refine (Finset.single_le_sum (fun J _ => norm_nonneg (W j J u p))
      (Finset.mem_univ I)).trans ?_
    exact Finset.single_le_sum (fun k _ =>
      Finset.sum_nonneg fun J _ => norm_nonneg (W k J u p))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hjm))
  change ChartJetBound x.source K w r (W j I)
  induction r generalizing j with
  | zero => exact hbase j (by omega) I
  | succ r ih =>
    refine (hbase j (by omega) I).of_chartPartial (fun a => ?_) hS hKS hw
    have hnext := ih (j + 1) (by omega) (Fin.cons a I)
    have hcorr (b : Fin j) (c : Fin l) :=
      (ih j (by omega) (Function.update I b c)).bilinear
        (hΓ a (I b) c) (ContinuousLinearMap.lsmul ℝ ℝ) hS hK hKS hw
    have hsum := ChartJetBound.sum (fun b => ChartJetBound.sum (hcorr b) hS hKS) hS hKS
    have hlow := (ih j (by omega) I).bilinear (smooth_chartPartial hS hP a)
      (ContinuousLinearMap.apply ℝ (Vec d)).flip hS hK hKS hw
    apply ((hnext.add hsum hS hKS).add hlow hS hKS).congr hS hKS
    intro u p hp
    exact chartPartial_linkChartJet_eq A hsphere u i j I a hp

/-- Covariant coordinate components through order `m` control the ordinary
ambient derivatives through order `m` on a compact chart piece. -/
theorem LinkAtlas.exists_linkChartOrdinaryDerivativeSum_le_on_compact
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (m : ℕ) {K : Set (Vec l)} (hK : IsCompact K)
    (hKS : K ⊆ (A.param i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u p, p ∈ K →
      linkChartOrdinaryDerivativeSum A i m u p ≤
        C * linkChartCovariantDerivativeSum A i m u p := by
  have h := (ordinaryJetDerivativeControl A hsphere i m hK hKS m 0
    (by omega) Fin.elim0).bounded
  obtain ⟨C, hC, hbound⟩ := h
  refine ⟨(m + 1 : ℝ) * C, by positivity, ?_⟩
  intro u p hp
  unfold linkChartOrdinaryDerivativeSum
  calc
    _ ≤ ∑ _ ∈ Finset.range (m + 1), C * linkChartCovariantDerivativeSum A i m u p :=
      Finset.sum_le_sum fun r hr =>
        hbound u p hp r (Nat.le_of_lt_succ (Finset.mem_range.mp hr))
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one, mul_assoc]

/-- On a compact chart piece, the ordinary and covariant jet norms are
equivalent, uniformly over all smooth normal sections. -/
theorem LinkAtlas.exists_linkChartJet_norm_comparison_on_compact
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (m : ℕ) {K : Set (Vec l)} (hK : IsCompact K)
    (hKS : K ⊆ (A.param i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u p, p ∈ K →
      (linkChartCovariantDerivativeSum A i m u p ≤
        C * linkChartOrdinaryDerivativeSum A i m u p) ∧
      (linkChartOrdinaryDerivativeSum A i m u p ≤
        C * linkChartCovariantDerivativeSum A i m u p) := by
  obtain ⟨C, hC, hforward⟩ := A.exists_linkChartCovariantDerivativeSum_le_on_compact hsphere i m hK hKS
  obtain ⟨D, _, hreverse⟩ := A.exists_linkChartOrdinaryDerivativeSum_le_on_compact hsphere i m hK hKS
  refine ⟨max C D, hC.trans (le_max_left _ _), fun u p hp => ⟨?_, ?_⟩⟩
  · exact (hforward u p hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (ordinaryDerivativeSum_nonneg A i m u p))
  · exact (hreverse u p hp).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (covariantDerivativeSum_nonneg A i m u p))


/-- The sum of squared norms of the ordinary derivatives evaluated at
tuples of coordinate unit vectors, through order `m`. -/
def linkChartOrdinaryDerivativeSquareSum (A : LinkAtlas l Γ) (i : Fin A.count)
    (m : ℕ) (u : SmoothNormalSection A) (p : Vec l) : ℝ :=
  ∑ j : Fin (m + 1), ∑ I : Fin j.val → Fin l,
    ‖iteratedFDeriv ℝ j.val (fun q => (u.val (A.param i q)).val) p
      (fun a => EuclideanSpace.single (I a) 1)‖ ^ 2

/-- The sum of squared norms of the ambient-frame covariant derivatives
through order `m`, before the chart volume factor. -/
def linkChartFrameDerivativeSquareSum (A : LinkAtlas l Γ) (i : Fin A.count)
    (m : ℕ) (u : SmoothNormalSection A) (p : Vec l) : ℝ :=
  ∑ j : Fin (m + 1), ∑ a : Fin j.val → Fin d,
    ‖linkFrameJet (A.param i) u.val j.val a p‖ ^ 2

private theorem ordinarySquareSum_comparison (A : LinkAtlas l Γ) (i : Fin A.count)
    (m : ℕ) (u : SmoothNormalSection A) (p : Vec l) :
    let N : ℝ := Fintype.card ((j : Fin (m + 1)) × (Fin j.val → Fin l))
    let T := linkChartOrdinaryDerivativeSquareSum A i m u p
    let S := linkChartOrdinaryDerivativeSum A i m u p
    T ≤ N * S ^ 2 ∧ S ^ 2 ≤ N * T := by
  intro N T S
  let J := (j : Fin (m + 1)) × (Fin j.val → Fin l)
  let f (q : Vec l) := (u.val (A.param i q)).val
  let v (j : J) := ‖iteratedFDeriv ℝ j.1.val f p
    (fun a => EuclideanSpace.single (j.2 a) 1)‖
  have hT : T = ∑ j : J, (v j) ^ 2 := by
    exact (Fintype.sum_sigma (fun j : J => (v j) ^ 2)).symm
  have hS : S = ∑ j : Fin (m + 1), ‖iteratedFDeriv ℝ j.val f p‖ := by
    exact (Fin.sum_univ_eq_sum_range _ _).symm
  constructor
  · rw [hT]
    have hbound (j : J) : v j ≤ S := by
      have hprod : (∏ a : Fin j.1.val, ‖(EuclideanSpace.single (j.2 a) 1 : Vec l)‖) = 1 := by
        have hnorm (a : Fin j.1.val) : ‖(EuclideanSpace.single (j.2 a) 1 : Vec l)‖ = 1 := by
          simpa only [EuclideanSpace.basisFun_apply] using
            (EuclideanSpace.basisFun (Fin l) ℝ).orthonormal.norm_eq_one (j.2 a)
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

set_option maxHeartbeats 800000 in
private theorem covariantSquareSum_comparison (A : LinkAtlas l Γ)
    (i : Fin A.count) (m : ℕ) {K : Set (Vec l)} (hK : IsCompact K)
    (hKS : K ⊆ (A.param i).source) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u p, p ∈ K →
      let T := linkChartFrameDerivativeSquareSum A i m u p
      let S := linkChartCovariantDerivativeSum A i m u p
      T ≤ B * S ^ 2 ∧ S ^ 2 ≤ B * T := by
  have h₁ (j : Fin (m + 1)) := A.exists_norm_linkFrameJet_le_sum_chartJet_on_compact i K hK hKS j.val
  have h₂ (j : Fin (m + 1)) := A.exists_norm_linkChartJet_le_frameNorm_on_compact i j.val K hK hKS
  choose b hb hbnd using h₁
  choose c hc hcnd using h₂
  let B : ℝ := ∑ j : Fin (m + 1), ∑ _a : Fin j.val → Fin d, b j ^ 2
  let C : ℝ := ∑ j : Fin (m + 1), ∑ _I : Fin j.val → Fin l, c j
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun _ _ => hc j
  refine ⟨max B (C ^ 2), hB.trans (le_max_left _ _), ?_⟩
  intro u p hp T S
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS : 0 ≤ S := covariantDerivativeSum_nonneg A i m u p
  constructor
  · have hsum (j : Fin (m + 1)) :
        (∑ I : Fin j.val → Fin l, ‖linkChartJet (A.param i) u.val j.val p I‖) ≤ S :=
      Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_range.mpr j.isLt)
    have hbnd' (j : Fin (m + 1)) (a : Fin j.val → Fin d) :
        ‖linkFrameJet (A.param i) u.val j.val a p‖ ≤ b j * S :=
      (hbnd j u p hp a).trans (mul_le_mul_of_nonneg_left (hsum j) (hb j))
    calc
      T ≤ ∑ j : Fin (m + 1), ∑ _a : Fin j.val → Fin d, b j ^ 2 * S ^ 2 := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => ?_
        rw [← mul_pow]
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hb j) hS)).2 (hbnd' j a)
      _ = B * S ^ 2 := by simp_rw [B, Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · have hsum (j : Fin (m + 1)) :
        (∑ a : Fin j.val → Fin d, ‖linkFrameJet (A.param i) u.val j.val a p‖ ^ 2) ≤ T :=
      Finset.single_le_sum
        (f := fun k : Fin (m + 1) => ∑ a : Fin k.val → Fin d,
          ‖linkFrameJet (A.param i) u.val k.val a p‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have hbound (j : Fin (m + 1)) (I : Fin j.val → Fin l) :
        ‖linkChartJet (A.param i) u.val j.val p I‖ ≤ c j * Real.sqrt T :=
      (hcnd j u p hp I).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hsum j)) (hc j))
    have hsum_bound : S ≤ C * Real.sqrt T := by
      unfold S linkChartCovariantDerivativeSum
      rw [← Fin.sum_univ_eq_sum_range]
      calc
        _ ≤ ∑ j : Fin (m + 1), ∑ _I : Fin j.val → Fin l, c j * Real.sqrt T :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun I _ => hbound j I
        _ = _ := by simp_rw [C, Finset.sum_mul]
    calc
      S ^ 2 ≤ (C * Real.sqrt T) ^ 2 :=
        (sq_le_sq₀ hS (mul_nonneg hC (Real.sqrt_nonneg _))).2 hsum_bound
      _ = C ^ 2 * T := by rw [mul_pow, Real.sq_sqrt hT]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hT

/-- At any order, the squared ordinary-coordinate and ambient-frame
covariant jet norms are comparable on a compact chart piece. -/
theorem LinkAtlas.exists_linkChartJet_squareNorm_comparison_on_compact
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (m : ℕ) {K : Set (Vec l)} (hK : IsCompact K)
    (hKS : K ⊆ (A.param i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u p, p ∈ K →
      let T := linkChartOrdinaryDerivativeSquareSum A i m u p
      let S := linkChartFrameDerivativeSquareSum A i m u p
      T ≤ C * S ∧ S ≤ C * T := by
  obtain ⟨C, hC, hbound⟩ := A.exists_linkChartJet_norm_comparison_on_compact hsphere i m hK hKS
  obtain ⟨B, hB, hBnd⟩ := covariantSquareSum_comparison A i m hK hKS
  let N : ℝ := Fintype.card ((j : Fin (m + 1)) × (Fin j.val → Fin l))
  have hN : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨N * C ^ 2 * B, by positivity, ?_⟩
  intro u p hp T S
  let O := linkChartOrdinaryDerivativeSum A i m u p
  let V := linkChartCovariantDerivativeSum A i m u p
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
