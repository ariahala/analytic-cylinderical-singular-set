import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyC2GraphCoefficients
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Holder.MeanValue

/-! # Hölder derivatives of the scalar minimal graph equation coefficients -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff InnerProductSpace NNReal Topology

noncomputable section

private theorem exists_lipschitzOnWith_of_contDiffAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (hS : IsCompact S) {f : E → F}
    (hf : ∀ p ∈ S, ContDiffAt ℝ 1 f p) : ∃ L, LipschitzOnWith L f S := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
  intro p hp
  obtain ⟨L, V, hV, hL⟩ := (hf p hp).exists_lipschitzOnWith
  exact ⟨L, V, mem_nhdsWithin_of_mem_nhds hV, hL⟩

private theorem exists_holderOnWith_of_contDiffAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (hS : IsCompact S) {f : E → F}
    (hf : ∀ p ∈ S, ContDiffAt ℝ 1 f p) {β : ℝ≥0} (hβ : β ≤ 1) :
    ∃ H, HolderOnWith H β f S := by
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_of_contDiffAt hS hf
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn fun p hp =>
    (hf p hp).continuousAt.continuousWithinAt
  exact ⟨_, hL.holderOnWith_of_norm_le (M := M.toNNReal)
    (fun p hp => (hM p hp).trans (Real.le_coe_toNNReal M)) hβ⟩

private theorem holderOnWith_prodMk {E F G : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F] [PseudoMetricSpace G]
    {S : Set E} {f : E → F} {g : E → G} {H I β : ℝ≥0}
    (hf : HolderOnWith H β f S) (hg : HolderOnWith I β g S) :
    HolderOnWith (max H I) β (fun p => (f p, g p)) S := by
  refine HolderOnWith.of_dist_le fun p hp q hq => ?_
  rw [Prod.dist_eq, max_le_iff]
  exact ⟨(hf.mono_const (le_max_left H I)).dist_le hp hq,
    (hg.mono_const (le_max_right H I)).dist_le hp hq⟩

private theorem exists_holderOnWith_comp_of_contDiffAt {E F G : Type*}
    [PseudoMetricSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : Set E} (hS : IsCompact S) {f : E → F} {g : F → G}
    {H β : ℝ≥0} (hβ : 0 < β) (hf : HolderOnWith H β f S)
    (hg : ∀ p ∈ S, ContDiffAt ℝ 1 g (f p)) : ∃ L, HolderOnWith L β (g ∘ f) S := by
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_of_contDiffAt (hS.image_of_continuousOn
    (hf.continuousOn hβ)) (f := g) (by rintro _ ⟨p, hp, rfl⟩; exact hg p hp)
  exact ⟨_, by simpa only [one_mul] using hL.holderOnWith.comp hf (mapsTo_image f S)⟩

private theorem exists_holderOnWith_fderiv_comp_of_contDiffAt {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : Set E} (hS : IsCompact S) {f : E → F} {g : F → G}
    {H β : ℝ≥0} (hβ : 0 < β) (hβ₁ : β ≤ 1)
    (hf : ∀ p ∈ S, ContDiffAt ℝ 1 f p) (hDf : HolderOnWith H β (fderiv ℝ f) S)
    (hg : ∀ p ∈ S, ContDiffAt ℝ 2 g (f p)) :
    ∃ L, HolderOnWith L β (fderiv ℝ (g ∘ f)) S := by
  obtain ⟨Hf, hHf⟩ := exists_holderOnWith_of_contDiffAt hS hf hβ₁
  obtain ⟨Hg, hHg⟩ := exists_holderOnWith_comp_of_contDiffAt hS hβ hHf
    (fun p hp => (hg p hp).fderiv_right (m := 1) (by decide))
  let C : ((F →L[ℝ] G) × (E →L[ℝ] F)) → (E →L[ℝ] G) := fun t => t.1.comp t.2
  have hC : ContDiff ℝ 1 C := contDiff_fst.clm_comp contDiff_snd
  obtain ⟨L, hL⟩ := exists_holderOnWith_comp_of_contDiffAt hS hβ
    (holderOnWith_prodMk hHg hDf) (fun _ _ => hC.contDiffAt)
  refine ⟨L, fun p hp q hq => ?_⟩
  have he (x : E) (hx : x ∈ S) : fderiv ℝ (g ∘ f) x =
      C ((fderiv ℝ g ∘ f) x, fderiv ℝ f x) :=
    (((hg x hx).differentiableAt (by decide)).hasFDerivAt.comp x
      ((hf x hx).differentiableAt (by decide)).hasFDerivAt).fderiv
  rw [he p hp, he q hq]
  exact hL p hp q hq

private theorem holderOnWith_fderiv_prodMk {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : Set E} {f : E → F} {g : E → G} {H I β : ℝ≥0}
    (hf : ∀ p ∈ S, DifferentiableAt ℝ f p) (hg : ∀ p ∈ S, DifferentiableAt ℝ g p)
    (hDf : HolderOnWith H β (fderiv ℝ f) S) (hDg : HolderOnWith I β (fderiv ℝ g) S) :
    HolderOnWith (max H I) β (fderiv ℝ (fun p => (f p, g p))) S := by
  have h := (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := E) (F := F) (G := G) ℝ).isometry
    |>.comp_holderOnWith (holderOnWith_prodMk hDf hDg)
  intro p hp q hq
  rw [(hf p hp).fderiv_prodMk (hg p hp), (hf q hq).fderiv_prodMk (hg q hq)]
  exact h p hp q hq

variable {l d : ℕ} {Γ : Set (Vec d)}

private abbrev ChartJet (l d : ℕ) := Vec d × (Vec l →L[ℝ] Vec d)

private abbrev HeightJet (l d : ℕ) := Vec l × ChartJet l d

private def heightJet (A : LinkAtlas l Γ) (v : NormalSection Γ) (i : Fin A.count)
    (p : Vec l) : HeightJet l d :=
  let u := fun q => (v (A.param i q)).val
  (p, u p, fderiv ℝ u p)

private theorem contDiffAt_heightJet (A : LinkAtlas l Γ) {v : NormalSection Γ}
    (hv : isC2MinimalLinkGraph A v) {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source) : ContDiffAt ℝ 1 (heightJet A v i) p := by
  have hu := ((hv.2.2 i).1).contDiffAt ((A.param i).open_source.mem_nhds hp)
  exact contDiffAt_id.prodMk ((hu.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).prodMk
    (hu.fderiv_right (m := 1) (by decide)))

private theorem exists_holderOnWith_fderiv_heightJet (A : LinkAtlas l Γ)
    {v : NormalSection Γ} (hv : isC2MinimalLinkGraph A v) {i : Fin A.count}
    {S : Set (Vec l)} (hS : IsCompact S) (hsub : S ⊆ (A.param i).source)
    {H β : ℝ≥0} (hβ : β ≤ 1)
    (hH : HolderOnWith H β (iteratedFDeriv ℝ 2 (fun q => (v (A.param i q)).val)) S) :
    ∃ L, HolderOnWith L β (fderiv ℝ (heightJet A v i)) S := by
  let u := fun q => (v (A.param i q)).val
  have hu (p : Vec l) (hp : p ∈ S) : ContDiffAt ℝ 2 u p :=
    ((hv.2.2 i).1).contDiffAt ((A.param i).open_source.mem_nhds (hsub hp))
  have hDu (p : Vec l) (hp : p ∈ S) : ContDiffAt ℝ 1 (fderiv ℝ u) p :=
    (hu p hp).fderiv_right (m := 1) (by decide)
  obtain ⟨L, hL⟩ := exists_holderOnWith_of_contDiffAt hS hDu hβ
  have hD₂ := (TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two u).2 hH
  have hpair := holderOnWith_fderiv_prodMk
    (fun p hp => (hu p hp).differentiableAt (by decide))
    (fun p hp => (hDu p hp).differentiableAt (by decide)) hL hD₂
  have hid : HolderOnWith 0 β (fderiv ℝ (id : Vec l → Vec l)) S := by
    have hi : fderiv ℝ (id : Vec l → Vec l) = fun _ => ContinuousLinearMap.id ℝ (Vec l) :=
      funext fun p => (hasFDerivAt_id p).fderiv
    rw [hi]
    exact HolderWith.const.holderOnWith S
  exact ⟨_, holderOnWith_fderiv_prodMk (fun _ _ => differentiableAt_id)
    (fun p hp => ((hu p hp).differentiableAt (by decide)).prodMk
      ((hDu p hp).differentiableAt (by decide))) hid hpair⟩

private def normalizePosition (y : Vec d) : Vec d := ‖y‖⁻¹ • y

private theorem contDiffAt_normalizePosition {y : Vec d} (hy : y ≠ 0) (n : ℕ∞ω) :
    ContDiffAt ℝ n (normalizePosition (d := d)) y :=
  ((contDiffAt_id.norm ℝ hy).inv (norm_ne_zero_iff.mpr hy)).smul contDiffAt_id

private def normalGraphChartJet (A : LinkAtlas l Γ) (i : Fin A.count) (z : HeightJet l d) :
    ChartJet l d :=
  let f := fun q => (A.param i q).val
  let Y := f z.1 + z.2.1
  (normalizePosition Y, (fderiv ℝ normalizePosition Y).comp (fderiv ℝ f z.1 + z.2.2))

private theorem normalGraph_position_ne_zero (A : LinkAtlas l Γ) {v : NormalSection Γ}
    (hv : isC2MinimalLinkGraph A v) (i : Fin A.count) (p : Vec l) :
    (A.param i p).val + (v (A.param i p)).val ≠ 0 := by
  intro h
  have hn := Metric.mem_sphere.mp (hv.2.1 (mem_range_self (A.param i p)))
  change dist (normalizePosition ((A.param i p).val + (v (A.param i p)).val)) 0 = 1 at hn
  simp [h, normalizePosition] at hn

private theorem normalGraphChartJet_heightJet_of_differentiableAt
    (A : LinkAtlas l Γ) (v : NormalSection Γ) {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source)
    (hu : DifferentiableAt ℝ (fun q => (v (A.param i q)).val) p)
    (hY : (A.param i p).val + (v (A.param i p)).val ≠ 0) :
    let x := fun q => (linkNormalGraphChart A v i q).val
    normalGraphChartJet A i (heightJet A v i p) = (x p, fderiv ℝ x p) := by
  intro x
  let f := fun q => (A.param i q).val
  let u := fun q => (v (A.param i q)).val
  have hf : DifferentiableAt ℝ f p :=
    (((A.smooth_param i 1).contDiffAt ((A.param i).open_source.mem_nhds hp))).differentiableAt (by decide)
  have hn : DifferentiableAt ℝ normalizePosition ((f + u) p) :=
    (contDiffAt_normalizePosition hY 1).differentiableAt (by decide)
  exact Prod.ext rfl (hn.hasFDerivAt.comp p (hf.hasFDerivAt.add hu.hasFDerivAt)).fderiv.symm

private theorem normalGraphChartJet_heightJet (A : LinkAtlas l Γ) {v : NormalSection Γ}
    (hv : isC2MinimalLinkGraph A v) {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source) :
    let x := fun q => (linkNormalGraphChart A v i q).val
    normalGraphChartJet A i (heightJet A v i p) = (x p, fderiv ℝ x p) :=
  normalGraphChartJet_heightJet_of_differentiableAt A v hp
    ((((hv.2.2 i).1).contDiffAt ((A.param i).open_source.mem_nhds hp)).differentiableAt
      (by decide))
    (normalGraph_position_ne_zero A hv i p)

private theorem contDiffAt_normalGraphChartJet (A : LinkAtlas l Γ) {v : NormalSection Γ}
    (hv : isC2MinimalLinkGraph A v) {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source) :
    ContDiffAt ℝ ∞ (normalGraphChartJet A i) (heightJet A v i p) := by
  let f := fun q => (A.param i q).val
  let z := heightJet A v i p
  let Y : HeightJet l d → Vec d := fun j => f j.1 + j.2.1
  have hf : ContDiffAt ℝ ∞ f p := contDiffAt_infty.mpr fun n =>
    (A.smooth_param i n).contDiffAt ((A.param i).open_source.mem_nhds hp)
  have hY : ContDiffAt ℝ ∞ Y z :=
    (hf.comp z contDiffAt_fst).add
      (contDiffAt_fst.comp z contDiffAt_snd)
  have hD : ContDiffAt ℝ ∞ (fun j : HeightJet l d => fderiv ℝ f j.1 + j.2.2) z :=
    ((hf.fderiv_right (m := ∞) (by simp)).comp z contDiffAt_fst).add
      (contDiffAt_snd.comp z contDiffAt_snd)
  have hN := contDiffAt_normalizePosition (normalGraph_position_ne_zero A hv i p) ∞
  exact (hN.comp z hY).prodMk
    (((hN.fderiv_right (m := ∞) (by simp)).comp z hY).clm_comp hD)

private def inverseMetricOfChartJet (a b : Fin l) (z : ChartJet l d) : ℝ :=
  (Matrix.gram ℝ (fun j => z.2 (EuclideanSpace.single j 1)))⁻¹ a b

private theorem contDiffAt_inverseMetricOfChartJet (A : LinkAtlas l Γ)
    {v : NormalSection Γ} (hv : isC2MinimalLinkGraph A v) {i : Fin A.count}
    {p : Vec l} (hp : p ∈ (A.param i).source) (a b : Fin l) :
    ContDiffAt ℝ ∞ (inverseMetricOfChartJet a b)
      (normalGraphChartJet A i (heightJet A v i p)) := by
  rw [normalGraphChartJet_heightJet A hv hp]
  let x := fun q => (linkNormalGraphChart A v i q).val
  let D := fderiv ℝ x p
  let X (z : ChartJet l d) (j : Fin l) := z.2 (EuclideanSpace.single j 1)
  have hX : ContDiffAt ℝ ∞ X (x p, D) := contDiffAt_pi.mpr fun _ =>
    contDiffAt_snd.clm_apply contDiffAt_const
  have hlin : LinearIndependent ℝ (X (x p, D)) := by
    have h := (EuclideanSpace.basisFun (Fin l) ℝ).toBasis.linearIndependent.map'
      D.toLinearMap (LinearMap.ker_eq_bot.mpr ((hv.2.2 i).2 p hp).1)
    simp only [Function.comp_def, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] at h
    exact h
  exact (analyticAt_inverseGram_apply
    (Matrix.posDef_gram_of_linearIndependent hlin).det_pos.ne' a b).contDiffAt.comp _ hX

private theorem contDiffAt_normalProjectionOfChartJet (A : LinkAtlas l Γ)
    {v : NormalSection Γ} (hv : isC2MinimalLinkGraph A v) {i : Fin A.count}
    {p : Vec l} (hp : p ∈ (A.param i).source) :
    ContDiffAt ℝ ∞ (fun z : ChartJet l d => sphericalChartNormalProjection z.1 z.2)
      (normalGraphChartJet A i (heightJet A v i p)) := by
  rw [normalGraphChartJet_heightJet A hv hp]
  let x := fun q => (linkNormalGraphChart A v i q).val
  let f := fun q => (A.param i q).val
  let u := fun q => (v (A.param i q)).val
  have hnear := (A.param i).open_source.mem_nhds hp
  have hf := ((A.smooth_param i 1).contDiffAt hnear).differentiableAt (by decide)
  have hu := (((hv.2.2 i).1).contDiffAt hnear).differentiableAt (by decide)
  have hn : DifferentiableAt ℝ normalizePosition ((f + u) p) :=
    (contDiffAt_normalizePosition (normalGraph_position_ne_zero A hv i p) 1)
      |>.differentiableAt (by decide)
  have hx : DifferentiableAt ℝ x p := by
    change DifferentiableAt ℝ (normalizePosition ∘ (f + u)) p
    exact hn.comp p (hf.add hu)
  have hunit (q : Vec l) : ‖x q‖ = 1 :=
    dist_zero_right (x q) ▸ Metric.mem_sphere.mp (hv.2.1 (mem_range_self (A.param i q)))
  have horth (w : Vec l) : ⟪x p, fderiv ℝ x p w⟫_ℝ = 0 := by
    have hconst : (fun q => ‖x q‖ ^ 2) = fun _ => (1 : ℝ) :=
      funext fun q => by rw [hunit, one_pow]
    have h := congrArg (fun L : Vec l →L[ℝ] ℝ => L w) hx.hasFDerivAt.norm_sq.fderiv
    rw [hconst, (hasFDerivAt_const (x := p) (1 : ℝ)).fderiv, zero_apply, two_nsmul,
      add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h
    linarith only [h]
  have : CompleteSpace (Vec d →L[ℝ] Vec d) := FiniteDimensional.completeSpace ℝ _
  exact (analyticAt_sphericalChartNormalProjection (x p) (fderiv ℝ x p)
    (hunit p) ((hv.2.2 i).2 p hp).1 horth).contDiffAt

private theorem exists_holderOnWith_fderiv_of_heightJet (A : LinkAtlas l Γ)
    {v : NormalSection Γ} (hv : isC2MinimalLinkGraph A v) {i : Fin A.count}
    {S : Set (Vec l)} (hS : IsCompact S) (hsub : S ⊆ (A.param i).source)
    {H β : ℝ≥0} (hβ : 0 < β) (hβ₁ : β ≤ 1)
    (hH : HolderOnWith H β (iteratedFDeriv ℝ 2 (fun q => (v (A.param i q)).val)) S)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : HeightJet l d → E}
    {f : Vec l → E} (hf : EqOn f (g ∘ heightJet A v i) (A.param i).source)
    (hg : ∀ p ∈ S, ContDiffAt ℝ 2 g (heightJet A v i p)) :
    ∃ L, HolderOnWith L β (fderiv ℝ f) S := by
  obtain ⟨LJ, hLJ⟩ := exists_holderOnWith_fderiv_heightJet A hv hS hsub hβ₁ hH
  obtain ⟨L, hL⟩ := exists_holderOnWith_fderiv_comp_of_contDiffAt hS hβ hβ₁
    (fun p hp => contDiffAt_heightJet A hv (hsub hp)) hLJ hg
  refine ⟨L, fun p hp q hq => ?_⟩
  have he (x : Vec l) (hx : x ∈ S) : fderiv ℝ f x =
      fderiv ℝ (g ∘ heightJet A v i) x :=
    (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨_, (A.param i).open_source.mem_nhds (hsub hx), hf⟩).fderiv_eq
  rw [he p hp, he q hq]
  exact hL p hp q hq

/-- The derivative of each inverse-metric entry of a C² minimal graph is
Hölder on a compact subchart when the chart height has a Hölder Hessian. -/
theorem exists_holderOnWith_fderiv_c2MinimalLinkGraph_inverseMetric (A : LinkAtlas l Γ)
    {v : NormalSection Γ} (hv : isC2MinimalLinkGraph A v) {i : Fin A.count}
    {S : Set (Vec l)} (hS : IsCompact S) (hsub : S ⊆ (A.param i).source)
    {H β : ℝ≥0} (hβ : 0 < β) (hβ₁ : β ≤ 1)
    (hH : HolderOnWith H β (iteratedFDeriv ℝ 2 (fun q => (v (A.param i q)).val)) S)
    (a b : Fin l) :
    ∃ L, HolderOnWith L β (fderiv ℝ
      (fun q => (linkChartMetric (linkNormalGraphChart A v i) q)⁻¹ a b)) S := by
  apply exists_holderOnWith_fderiv_of_heightJet A hv hS hsub hβ hβ₁ hH
    (g := inverseMetricOfChartJet a b ∘ normalGraphChartJet A i)
  · intro p hp
    change _ = inverseMetricOfChartJet a b (normalGraphChartJet A i (heightJet A v i p))
    rw [normalGraphChartJet_heightJet A hv hp]
    rfl
  · intro p hp
    exact ((contDiffAt_inverseMetricOfChartJet A hv (hsub hp) a b).comp _
      (contDiffAt_normalGraphChartJet A hv (hsub hp))).of_le (by simp)

private def scalarRHSOfHeightJet (A : LinkAtlas l Γ) (i : Fin A.count) (z : HeightJet l d) :
    Vec d :=
  let f := fun q => (A.param i q).val
  let P := fun q => (sphericalNormalFiber Γ (A.param i q)).starProjection
  let J := normalGraphChartJet A i z
  let Q := sphericalChartNormalProjection J.1 J.2
  let M a b := inverseMetricOfChartJet a b J
  (Ring.inverse (1 - (P z.1 - Q))) (∑ a : Fin l, ∑ b : Fin l,
    ((sphericalChartHessianCoefficient (A.param i) z.1 a b - M a b • Q)
        (chartPartial a (chartPartial b f) z.1) +
      M a b • ((chartPartial a (chartPartial b P) z.1) z.2.1 +
        (chartPartial b P z.1) (z.2.2 (EuclideanSpace.single a 1)) +
        (chartPartial a P z.1) (z.2.2 (EuclideanSpace.single b 1)))))

private theorem scalarRHSOfHeightJet_eq (A : LinkAtlas l Γ)
    {v : NormalSection Γ} (hv : isC2MinimalLinkGraph A v) {i : Fin A.count}
    {p : Vec l} (hp : p ∈ (A.param i).source) :
    scalarRHSOfHeightJet A i (heightJet A v i p) = c2MinimalLinkGraphChartRHS A v i p := by
  unfold scalarRHSOfHeightJet
  dsimp only
  rw [normalGraphChartJet_heightJet A hv hp]
  rfl

set_option maxHeartbeats 825000 in
private theorem contDiffAt_scalarRHSOfHeightJet (A : LinkAtlas l Γ)
    (hmin : is_minimal_spherical_link A) {v : NormalSection Γ} (hv : isC2MinimalLinkGraph A v)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source)
    (hgap : let x := fun q => (linkNormalGraphChart A v i q).val
      ‖(sphericalNormalFiber Γ (A.param i p)).starProjection -
        sphericalChartNormalProjection (x p) (fderiv ℝ x p)‖ < 1) :
    ContDiffAt ℝ ∞ (scalarRHSOfHeightJet A i) (heightJet A v i p) := by
  let z := heightJet A v i p
  let f := fun q => (A.param i q).val
  let P := fun q => (sphericalNormalFiber Γ (A.param i q)).starProjection
  let J := normalGraphChartJet A i
  let Q (w : HeightJet l d) := sphericalChartNormalProjection (J w).1 (J w).2
  let M (a b : Fin l) := inverseMetricOfChartJet a b ∘ J
  let L (w : HeightJet l d) := (1 - (P w.1 - Q w) : Vec d →L[ℝ] Vec d)
  have hunit (θ : Γ) : ‖θ.val‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp (hmin.2.1 θ.property)
  have hnear := (A.param i).open_source.mem_nhds hp
  have hpart {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {g : Vec l → E} (hg : ContDiffAt ℝ ∞ g p) (a : Fin l) :
      ContDiffAt ℝ ∞ (chartPartial a g) p :=
    (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hlift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {g : Vec l → E} (hg : ContDiffAt ℝ ∞ g p) :
      ContDiffAt ℝ ∞ (fun w : HeightJet l d => g w.1) z :=
    hg.comp z contDiffAt_fst
  have hP : ContDiffAt ℝ ∞ P p := contDiffAt_infty.mpr fun n =>
    A.contDiffAt_sphericalNormalProjection hunit hp n
  have hB (a b : Fin l) : ContDiffAt ℝ ∞
      (fun q => sphericalChartHessianCoefficient (A.param i) q a b) p := by
    have hm : ContDiffAt ℝ ∞ (fun q => (linkChartMetric (A.param i) q)⁻¹ a b) p :=
      contDiffAt_infty.mpr fun n => A.contDiffAt_chartMetric_inv hp n a b
    refine (hm.smul hP).congr_of_eventuallyEq ?_
    filter_upwards [hnear] with q hq
    have h := congrArg (fun V : Submodule ℝ (Vec d) => V.starProjection)
      (sphericalNormalFiber_eq_orthogonal_radialChartDerivative A hq)
    exact congrArg (fun T : Vec d →L[ℝ] Vec d => (linkChartMetric (A.param i) q)⁻¹ a b • T)
      h.symm
  have hJ := contDiffAt_normalGraphChartJet A hv hp
  have hQ : ContDiffAt ℝ ∞ Q z := (contDiffAt_normalProjectionOfChartJet A hv hp).comp z hJ
  have hM (a b : Fin l) : ContDiffAt ℝ ∞ (M a b) z :=
    (contDiffAt_inverseMetricOfChartJet A hv hp a b).comp z hJ
  have hPz : ContDiffAt ℝ ∞ (fun w : HeightJet l d => P w.1) z := hlift hP
  have hL : ContDiffAt ℝ ∞ L z :=
    contDiffAt_const.sub (hPz.sub hQ)
  have : CompleteSpace (Vec d →L[ℝ] Vec d) := FiniteDimensional.completeSpace ℝ _
  have hgap' : ‖P z.1 - Q z‖ < 1 := by
    change ‖P p - sphericalChartNormalProjection (J z).1 (J z).2‖ < 1
    rw [show J z = _ from normalGraphChartJet_heightJet A hv hp]
    exact hgap
  obtain ⟨w, hw⟩ : IsUnit (L z) := isUnit_one_sub_of_norm_lt_one hgap'
  have hinv : ContDiffAt ℝ ∞ Ring.inverse (L z) := hw ▸ contDiffAt_ringInverse ℝ w
  have hu : ContDiffAt ℝ ∞ (fun j : HeightJet l d => j.2.1) z :=
    contDiffAt_fst.comp z contDiffAt_snd
  have hD : ContDiffAt ℝ ∞ (fun j : HeightJet l d => j.2.2) z :=
    contDiffAt_snd.comp z contDiffAt_snd
  refine (hinv.comp z hL).clm_apply ?_
  refine ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ContDiffAt.add ?_ ?_
  · have hf : ContDiffAt ℝ ∞ f p := contDiffAt_infty.mpr fun n =>
      (A.smooth_param i n).contDiffAt hnear
    exact ((hlift (hB a b)).sub ((hM a b).smul hQ)).clm_apply
      (hlift (hpart (hpart hf b) a))
  · exact (hM a b).smul ((((hlift (hpart (hpart hP b) a)).clm_apply hu).add
      ((hlift (hpart hP b)).clm_apply (hD.clm_apply contDiffAt_const))).add
      ((hlift (hpart hP a)).clm_apply (hD.clm_apply contDiffAt_const)))

/-- The derivative of the scalar height-equation forcing is Hölder on a
compact subchart with Hölder height Hessian and projection gap below one. -/
theorem exists_holderOnWith_fderiv_c2MinimalLinkGraph_scalarRHS (A : LinkAtlas l Γ)
    (hmin : is_minimal_spherical_link A) {v : NormalSection Γ} (hv : isC2MinimalLinkGraph A v)
    {i : Fin A.count} {S : Set (Vec l)} (hS : IsCompact S)
    (hsub : S ⊆ (A.param i).source) {H β : ℝ≥0} (hβ : 0 < β) (hβ₁ : β ≤ 1)
    (hH : HolderOnWith H β (iteratedFDeriv ℝ 2 (fun q => (v (A.param i q)).val)) S)
    (hgap : ∀ p ∈ S, let x := fun q => (linkNormalGraphChart A v i q).val
      ‖(sphericalNormalFiber Γ (A.param i p)).starProjection -
        sphericalChartNormalProjection (x p) (fderiv ℝ x p)‖ < 1) :
    ∃ L, HolderOnWith L β (fderiv ℝ (c2MinimalLinkGraphChartRHS A v i)) S := by
  apply exists_holderOnWith_fderiv_of_heightJet A hv hS hsub hβ hβ₁ hH
    (g := scalarRHSOfHeightJet A i)
  · exact fun p hp => (scalarRHSOfHeightJet_eq A hv hp).symm
  · exact fun p hp => (contDiffAt_scalarRHSOfHeightJet A hmin hv (hsub hp) (hgap p hp)).of_le
      (by simp)


/-- The principal matrix entries and the forcing of the scalar minimal-height
equation are smooth functions of the base point, height, and first derivative.
The forcing is smooth at the jets where the two normal projections differ
by less than one in operator norm. -/
theorem exists_c2MinimalLinkGraph_chart_smooth_firstJet_data (A : LinkAtlas l Γ)
    (hmin : is_minimal_spherical_link A) {v : NormalSection Γ} (hv : isC2MinimalLinkGraph A v)
    (i : Fin A.count) :
    let u (p : Vec l) := (v (A.param i p)).val
    let J (p : Vec l) := (p, u p, fderiv ℝ u p)
    ∃ (a : Fin l → Fin l → (Vec l × Vec d × (Vec l →L[ℝ] Vec d)) → ℝ)
      (F : (Vec l × Vec d × (Vec l →L[ℝ] Vec d)) → Vec d),
      (∀ m n (p : Vec l), p ∈ (A.param i).source →
        a m n (J p) = (linkChartMetric (linkNormalGraphChart A v i) p)⁻¹ m n ∧
        ContDiffAt ℝ ∞ (a m n) (J p)) ∧
      (∀ p ∈ (A.param i).source, F (J p) = c2MinimalLinkGraphChartRHS A v i p) ∧
      (∀ p ∈ (A.param i).source, (let x := fun q => (linkNormalGraphChart A v i q).val
        ‖(sphericalNormalFiber Γ (A.param i p)).starProjection -
          sphericalChartNormalProjection (x p) (fderiv ℝ x p)‖ < 1) →
        ContDiffAt ℝ ∞ F (J p)) := by
  intro u J
  refine ⟨fun m n => inverseMetricOfChartJet m n ∘ normalGraphChartJet A i,
    scalarRHSOfHeightJet A i, ?_, ?_, ?_⟩
  · intro m n p hp
    refine ⟨?_, (contDiffAt_inverseMetricOfChartJet A hv hp m n).comp _
      (contDiffAt_normalGraphChartJet A hv hp)⟩
    change inverseMetricOfChartJet m n (normalGraphChartJet A i (heightJet A v i p)) = _
    rw [normalGraphChartJet_heightJet A hv hp]
    rfl
  · exact fun p hp => scalarRHSOfHeightJet_eq A hv hp
  · exact fun p hp hgap => contDiffAt_scalarRHSOfHeightJet A hmin hv hp hgap

private def curvatureCorrectionOfHeightJet (A : LinkAtlas l Γ) (i : Fin A.count)
    (z : HeightJet l d) : Vec d →L[ℝ] Vec d :=
  let P := (sphericalNormalFiber Γ (A.param i z.1)).starProjection
  let J := normalGraphChartJet A i z
  let Q := sphericalChartNormalProjection J.1 J.2
  ‖(A.param i z.1).val + z.2.1‖ •
    (Ring.inverse (1 - (P - Q))).comp (Ring.inverse (1 - (Q - P)))

set_option maxHeartbeats 850000 in
private theorem contDiffAt_curvatureCorrectionOfHeightJet (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {v : NormalSection Γ} (hv : isC2MinimalLinkGraph A v)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source)
    (hgap : let x := fun q => (linkNormalGraphChart A v i q).val
      ‖(sphericalNormalFiber Γ (A.param i p)).starProjection -
        sphericalChartNormalProjection (x p) (fderiv ℝ x p)‖ < 1) :
    ContDiffAt ℝ ∞ (curvatureCorrectionOfHeightJet A i) (heightJet A v i p) := by
  let z := heightJet A v i p
  let f := fun q => (A.param i q).val
  let Y : HeightJet l d → Vec d := fun j => f j.1 + j.2.1
  let P (j : HeightJet l d) := (sphericalNormalFiber Γ (A.param i j.1)).starProjection
  let J := normalGraphChartJet A i
  let Q (j : HeightJet l d) := sphericalChartNormalProjection (J j).1 (J j).2
  let L (j : HeightJet l d) := (1 - (P j - Q j) : Vec d →L[ℝ] Vec d)
  let R (j : HeightJet l d) := (1 - (Q j - P j) : Vec d →L[ℝ] Vec d)
  have hf : ContDiffAt ℝ ∞ f p := contDiffAt_infty.mpr fun n =>
    (A.smooth_param i n).contDiffAt ((A.param i).open_source.mem_nhds hp)
  have hY : ContDiffAt ℝ ∞ Y z :=
    (hf.comp z contDiffAt_fst).add (contDiffAt_fst.comp z contDiffAt_snd)
  have hP : ContDiffAt ℝ ∞ P z :=
    (contDiffAt_infty.mpr (fun n => A.contDiffAt_sphericalNormalProjection hsphere hp n))
      |>.comp z contDiffAt_fst
  have hQ : ContDiffAt ℝ ∞ Q z :=
    (contDiffAt_normalProjectionOfChartJet A hv hp).comp z (contDiffAt_normalGraphChartJet A hv hp)
  have hL : ContDiffAt ℝ ∞ L z := contDiffAt_const.sub (hP.sub hQ)
  have hR : ContDiffAt ℝ ∞ R z := contDiffAt_const.sub (hQ.sub hP)
  have hgap' : ‖P z - Q z‖ < 1 := by
    change ‖P z - sphericalChartNormalProjection (J z).1 (J z).2‖ < 1
    rw [show J z = _ from normalGraphChartJet_heightJet A hv hp]
    exact hgap
  letI : CompleteSpace (Vec d →L[ℝ] Vec d) := FiniteDimensional.completeSpace ℝ _
  obtain ⟨W, hW⟩ : IsUnit (L z) := isUnit_one_sub_of_norm_lt_one hgap'
  obtain ⟨U, hU⟩ : IsUnit (R z) := isUnit_one_sub_of_norm_lt_one (by rwa [norm_sub_rev])
  have hiL : ContDiffAt ℝ ∞ Ring.inverse (L z) := hW ▸ contDiffAt_ringInverse ℝ W
  have hiR : ContDiffAt ℝ ∞ Ring.inverse (R z) := hU ▸ contDiffAt_ringInverse ℝ U
  exact (hY.norm ℝ (normalGraph_position_ne_zero A hv i p)).smul
    ((hiL.comp z hL).clm_comp (hiR.comp z hR))

set_option maxHeartbeats 1900000 in
/-- The inverse metric, scalar forcing, and change of curvature coordinates
are functions of the value and first derivative of the height. Their identities
hold for differentiable normal heights, and they are smooth at the minimal
base graph in the small projection gap. -/
theorem exists_minimalLinkGraph_chart_smooth_curvature_data (A : LinkAtlas l Γ)
    (hmin : is_minimal_spherical_link A) {v : NormalSection Γ} (hv : isC2MinimalLinkGraph A v)
    (i : Fin A.count) :
    ∃ (a : Fin l → Fin l → (Vec l × Vec d × (Vec l →L[ℝ] Vec d)) → ℝ)
      (F : (Vec l × Vec d × (Vec l →L[ℝ] Vec d)) → Vec d)
      (B : (Vec l × Vec d × (Vec l →L[ℝ] Vec d)) → Vec d →L[ℝ] Vec d),
      (∀ (w : NormalSection Γ) (p : Vec l), p ∈ (A.param i).source →
        let u := fun q => (w (A.param i q)).val
        let z := (p, u p, fderiv ℝ u p)
        let x := linkNormalGraphChart A w i
        let P := (sphericalNormalFiber Γ (A.param i p)).starProjection
        let Q := sphericalChartNormalProjection (x p).val (fderiv ℝ (fun q => (x q).val) p)
        DifferentiableAt ℝ u p →
          (∀ m n, a m n z = (linkChartMetric x p)⁻¹ m n) ∧
          F z = c2MinimalLinkGraphChartRHS A w i p ∧
          B z = ‖(A.param i p).val + u p‖ •
            (Ring.inverse (1 - (P - Q))).comp (Ring.inverse (1 - (Q - P)))) ∧
      (∀ p ∈ (A.param i).source,
        let u := fun q => (v (A.param i q)).val
        let z := (p, u p, fderiv ℝ u p)
        let x := fun q => (linkNormalGraphChart A v i q).val
        ‖(sphericalNormalFiber Γ (A.param i p)).starProjection -
          sphericalChartNormalProjection (x p) (fderiv ℝ x p)‖ < 1 →
        (∀ m n, ContDiffAt ℝ ∞ (a m n) z) ∧ ContDiffAt ℝ ∞ F z ∧ ContDiffAt ℝ ∞ B z) := by
  have hsphere (θ : Γ) : ‖θ.val‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp (hmin.2.1 θ.property)
  refine ⟨fun m n => inverseMetricOfChartJet m n ∘ normalGraphChartJet A i,
    scalarRHSOfHeightJet A i, curvatureCorrectionOfHeightJet A i, ?_, ?_⟩
  · intro w p hp u z x P Q hu
    have hY : (A.param i p).val + u p ≠ 0 := by
      intro he
      have hz := Metric.mem_sphere.mp (linkDirection_mem_sphere w (A.param i p) (hsphere _))
      change dist (‖(A.param i p).val + u p‖⁻¹ • ((A.param i p).val + u p)) 0 = 1 at hz
      simp [he] at hz
    have hJ : normalGraphChartJet A i z = ((x p).val, fderiv ℝ (fun q => (x q).val) p) :=
      normalGraphChartJet_heightJet_of_differentiableAt A w hp hu hY
    refine ⟨fun m n => ?_, ?_, ?_⟩
    · change inverseMetricOfChartJet m n (normalGraphChartJet A i z) = _
      rw [hJ]
      rfl
    · unfold scalarRHSOfHeightJet
      dsimp only
      rw [hJ]
      rfl
    · unfold curvatureCorrectionOfHeightJet
      dsimp only
      rw [hJ]
  · intro p hp u z x hgap
    refine ⟨fun m n => ?_, contDiffAt_scalarRHSOfHeightJet A hmin hv hp hgap,
      contDiffAt_curvatureCorrectionOfHeightJet A hsphere hv hp hgap⟩
    exact (contDiffAt_inverseMetricOfChartJet A hv hp m n).comp _
      (contDiffAt_normalGraphChartJet A hv hp)

end

end Schauder.Analyticity
