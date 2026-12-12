import Schauder.Analyticity.GeometricParametrization.SimonInput.AnnularComparison
import Schauder.Analyticity.Foundations.StandingHypotheses.LinkModel

/-! # First derivatives of the deformed link correction on compact chart cores -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped BigOperators ContDiff InnerProductSpace Topology

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

private theorem contDiffAt_normalize {y : Vec d} (hy : y ≠ 0) (n : ℕ∞ω) :
    ContDiffAt ℝ n (fun x : Vec d => ‖x‖⁻¹ • x) y :=
  ((contDiffAt_id.norm ℝ hy).inv (norm_ne_zero_iff.mpr hy)).smul contDiffAt_id

private theorem add_normal_ne_zero (v : NormalSection Γ) (θ : Γ) (hθ : ‖θ.val‖ = 1) :
    θ.val + (v θ).val ≠ 0 := by
  have horth : ⟪θ.val, (v θ).val⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (mem_insert θ.val (linkVelocities Γ θ))) (v θ).property
  have hsq : ‖θ.val + (v θ).val‖ ^ 2 = 1 + ‖(v θ).val‖ ^ 2 := by
    simp only [norm_add_sq_real, horth, hθ, one_pow, mul_zero, add_zero]
  intro h
  rw [h, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hsq
  linarith only [hsq, sq_nonneg ‖(v θ).val‖]

/-- The correction from the reference link to its spherical normal graph is smooth
in every chart. -/
theorem contDiffOn_linkDirection_sub (v : SmoothNormalSection A)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) :
    ContDiffOn ℝ ∞ (fun q => linkDirection v.val (A.param i q) - (A.param i q).val)
      (A.param i).source := by
  intro p hp
  have hpN := (A.param i).open_source.mem_nhds hp
  have hf := (contDiffOn_infty.mpr (A.smooth_param i)).contDiffAt hpN
  have hv := (contDiffOn_infty.mpr (v.property i)).contDiffAt hpN
  have hn := contDiffAt_normalize (add_normal_ne_zero v.val (A.param i p) (hs (A.param i p))) ∞
  exact ((hn.comp p (hf.add hv)).sub hf).contDiffWithinAt

private theorem eventually_linkDirection_sub_lt (chart : NormalizedLinkChart A k)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count)
    {K : Set (Vec l)} (hK : IsCompact K) (hKS : K ⊆ (A.param i).source)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ b : chart.domain in 𝓝 (⟨0, chart.zero_mem⟩ : chart.domain),
      ∀ p ∈ K,
        let u := fun q => linkDirection (chart.height b).val (A.param i q) - (A.param i q).val
        ‖u p‖ < η ∧ ‖fderiv ℝ u p‖ < η := by
  let f := fun q => (A.param i q).val
  let D := fderiv ℝ f
  let N := fun y : Vec d => ‖y‖⁻¹ • y
  let J := Vec d × (Vec l →L[ℝ] Vec d)
  let Y (z : Vec l × J) := f z.1 + z.2.1
  let F (z : Vec l × J) : J :=
    (N (Y z) - f z.1, (fderiv ℝ N (Y z)).comp (D z.1 + z.2.2) - D z.1)
  have hf : ContDiffOn ℝ 2 f (A.param i).source := A.smooth_param i 2
  have hNf : N ∘ f = f := funext fun q => by
    change ‖(A.param i q).val‖⁻¹ • (A.param i q).val = (A.param i q).val
    rw [hs, inv_one, one_smul]
  have hne (p : Vec l) : f p ≠ 0 := by
    intro h
    have hn := hs (A.param i p)
    change ‖f p‖ = 1 at hn
    rw [h, norm_zero] at hn
    exact zero_ne_one hn
  have hzero (p : Vec l) (hp : p ∈ K) : F (p, 0) = 0 := by
    have hf₁ := (hf.contDiffAt ((A.param i).open_source.mem_nhds (hKS hp))).differentiableAt
      (by decide : (2 : ℕ∞ω) ≠ 0)
    have hn := (contDiffAt_normalize (hne p) 1).differentiableAt (by decide : (1 : ℕ∞ω) ≠ 0)
    have hd := (hn.hasFDerivAt.comp p hf₁.hasFDerivAt).fderiv
    change fderiv ℝ (N ∘ f) p = (fderiv ℝ N (f p)).comp (D p) at hd
    rw [hNf] at hd
    change (N (f p + 0) - f p, (fderiv ℝ N (f p + 0)).comp (D p + 0) - D p) = (0, 0)
    have hpos : N (f p) = f p := congrFun hNf p
    rw [add_zero, add_zero, ← hd, hpos, sub_self, sub_self]
  have hcont (p : Vec l) (hp : p ∈ K) : ContinuousAt F (p, 0) := by
    have hf₂ := hf.contDiffAt ((A.param i).open_source.mem_nhds (hKS hp))
    have hf₀ : ContinuousAt (f ∘ (Prod.fst : Vec l × J → Vec l)) (p, 0) :=
      hf₂.continuousAt.comp continuousAt_fst
    have hD₀ : ContinuousAt (fun z : Vec l × J => D z.1) (p, 0) :=
      (hf₂.fderiv_right (m := 1) (by decide)).continuousAt.comp continuousAt_fst
    have hY : ContinuousAt Y (p, 0) := hf₀.add (continuousAt_fst.comp continuousAt_snd)
    have hY₀ : Y (p, 0) = f p := add_zero _
    have hn : ContDiffAt ℝ 2 N (Y (p, 0)) :=
      contDiffAt_normalize (hY₀.symm ▸ hne p) 2
    exact ((hn.continuousAt.comp hY).sub hf₀).prodMk
      ((((hn.fderiv_right (m := 1) (by decide)).continuousAt.comp hY).clm_comp
        (hD₀.add (continuousAt_snd.comp continuousAt_snd))).sub hD₀)
  let U := {z : Vec l × J | ‖F z‖ < η}
  have hU : U ∈ (𝓝ˢ K) ×ˢ 𝓝 (0 : J) := by
    apply hK.mem_nhdsSet_prod_of_forall
    intro p hp
    rw [← nhds_prod_eq]
    exact (hcont p hp).norm (Iio_mem_nhds (by simpa only [hzero p hp, norm_zero] using hη))
  obtain ⟨⟨V, δ⟩, ⟨hV, hδ⟩, hprod⟩ := ((hasBasis_nhdsSet K).prod (Metric.nhds_basis_ball)).mem_iff.mp hU
  filter_upwards [chart.height_tendsto i K hK hKS 0 (by decide) δ hδ,
    chart.height_tendsto i K hK hKS 1 (by decide) δ hδ] with b h₀ h₁
  intro p hp
  let v := fun q => ((chart.height b).val (A.param i q)).val
  let u := fun q => linkDirection (chart.height b).val (A.param i q) - (A.param i q).val
  have hv₀ : ‖v p‖ < δ := by simpa only [norm_iteratedFDeriv_zero] using h₀ p hp
  have hv₁ : ‖fderiv ℝ v p‖ < δ := by simpa only [norm_iteratedFDeriv_one] using h₁ p hp
  have hpV := hV.2 hp
  have hjet : (v p, fderiv ℝ v p) ∈ ball (0 : J) δ := by
    simpa only [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] using And.intro hv₀ hv₁
  have hbound : ‖F (p, v p, fderiv ℝ v p)‖ < η := hprod ⟨hpV, hjet⟩
  have hpN := (A.param i).open_source.mem_nhds (hKS hp)
  have hf' : DifferentiableAt ℝ f p :=
    ((A.smooth_param i 1).contDiffAt hpN).differentiableAt (by decide)
  have hv' : DifferentiableAt ℝ v p :=
    (((chart.height b).property i 1).contDiffAt hpN).differentiableAt (by decide)
  have hn : DifferentiableAt ℝ N ((f + v) p) := (contDiffAt_normalize
    (add_normal_ne_zero (chart.height b).val (A.param i p) (hs (A.param i p))) 1).differentiableAt
    (by decide : (1 : ℕ∞ω) ≠ 0)
  have hd : fderiv ℝ u p = (F (p, v p, fderiv ℝ v p)).2 := by
    change fderiv ℝ (N ∘ (f + v) - f) p =
      (fderiv ℝ N ((f + v) p)).comp (D p + fderiv ℝ v p) - D p
    exact ((hn.hasFDerivAt.comp p (hf'.hasFDerivAt.add hv'.hasFDerivAt)).sub
      hf'.hasFDerivAt).fderiv
  rw [Prod.norm_def, max_lt_iff] at hbound
  exact ⟨hbound.1, hd.symm ▸ hbound.2⟩

/-- On the doubled cores of a finite annular chart cover, one parameter ball makes
the deformed link correction and its chart derivative uniformly small. -/
theorem NormalizedLinkChart.exists_ball_linkDirection_sub_lt
    (chart : NormalizedLinkChart A k) (C : AnnularChartCover A)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ball 0 r ⊆ chart.domain ∧
      ∀ b : chart.domain, ‖b.val‖ < r → ∀ (i : Fin C.count) p,
        p ∈ closedBall (C.center i) (2 * C.radius i) →
        let u := fun q => linkDirection (chart.height b).val (A.param (C.index i) q) -
          (A.param (C.index i) q).val
        ‖u p‖ < η ∧ ‖fderiv ℝ u p‖ < η := by
  let zero : chart.domain := ⟨0, chart.zero_mem⟩
  have hsmall : ∀ᶠ b : chart.domain in 𝓝 zero, ∀ i : Fin C.count,
      ∀ p ∈ closedBall (C.center i) (2 * C.radius i),
        let u := fun q => linkDirection (chart.height b).val (A.param (C.index i) q) -
          (A.param (C.index i) q).val
        ‖u p‖ < η ∧ ‖fderiv ℝ u p‖ < η :=
    eventually_all.mpr fun i => eventually_linkDirection_sub_lt chart hs (C.index i)
      (isCompact_closedBall _ _) (C.good i).2 hη
  obtain ⟨s, hs₀, hdomain⟩ := Metric.mem_nhds_iff.mp (chart.isOpen_domain.mem_nhds chart.zero_mem)
  obtain ⟨t, ht, hheight⟩ := Metric.eventually_nhds_iff_ball.mp hsmall
  refine ⟨min s t, lt_min hs₀ ht, (ball_subset_ball (min_le_left _ _)).trans hdomain, ?_⟩
  intro b hb
  have hb' : b ∈ ball zero t := by
    change dist b.val 0 < t
    exact (dist_zero_right b.val).symm ▸ (hb.trans_le (min_le_right s t))
  exact hheight b hb'

/-- The first derivatives of the reference charts have one bound on the doubled
cores of a finite annular chart cover. -/
theorem AnnularChartCover.exists_bound_norm_fderiv_param (C : AnnularChartCover A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (i : Fin C.count) p,
      p ∈ closedBall (C.center i) (2 * C.radius i) →
      ‖fderiv ℝ (fun q => (A.param (C.index i) q).val) p‖ ≤ M := by
  have h (i : Fin C.count) := (isCompact_closedBall (C.center i) (2 * C.radius i))
    |>.exists_bound_of_continuousOn
      ((((A.smooth_param (C.index i) 2).fderiv_of_isOpen (A.param (C.index i)).open_source
        (m := 1) (by decide)).continuousOn).mono (C.good i).2)
  choose B hB using h
  refine ⟨∑ i, max (B i) 0, Finset.sum_nonneg fun i _ => le_max_right (B i) 0, ?_⟩
  intro i p hp
  exact (hB i p hp).trans ((le_max_left _ _).trans <|
    Finset.single_le_sum (fun j _ => le_max_right (B j) 0) (Finset.mem_univ i))

end Schauder.Analyticity
