import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.CompactAreaCovectorTaylor
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonMinimalLinkAreaTaylor

/-! # Uniform quadratic area-covector bounds on the angular chart cores -/

namespace Schauder.Analyticity

open ContinuousLinearMap Filter Metric Set
open scoped ContDiff NNReal Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem contDiffOn_labelPartial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {S : Set (Vec l)} (hO : IsOpen (U ×ˢ S)) {f : E × Vec l → F}
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ S)) :
    ContDiffOn ℝ ∞ (fun z : E × Vec l => fderiv ℝ (fun b => f (b,z.2)) z.1) (U ×ˢ S) := by
  refine ((hf.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_comp
    (contDiffOn_const (c := inl ℝ E (Vec l)))).congr ?_
  intro z hz
  exact (((hf.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp z.1
    (hasFDerivAt_prodMk_left z.1 z.2)).fderiv

private theorem contDiffOn_angularPartial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {S : Set (Vec l)} (hO : IsOpen (U ×ˢ S)) {f : E × Vec l → F}
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ S)) :
    ContDiffOn ℝ ∞ (fun z : E × Vec l => fderiv ℝ (fun y => f (z.1,y)) z.2) (U ×ˢ S) := by
  refine ((hf.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_comp
    (contDiffOn_const (c := inr ℝ E (Vec l)))).congr ?_
  intro z hz
  exact (((hf.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp z.2
    (hasFDerivAt_prodMk_right z.1 z.2)).fderiv

private theorem contDiffAt_gram_det_of_columns
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N D : ℕ} {u : Fin N → Z → Vec D} {z : Z}
    (hu : ∀ j, ContDiffAt ℝ ∞ (u j) z) :
    ContDiffAt ℝ ∞ (fun y => (Matrix.gram ℝ (fun i => u i y)).det) z := by
  simp only [Matrix.det_apply', Matrix.gram_apply]
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
  exact contDiffAt_prod fun j _ => (hu (σ j)).inner ℝ (hu j)

set_option maxHeartbeats 1500000 in
/-- In independent covariant first jets, the normalized area density is
jointly smooth near each chart point and the zero jet. -/
theorem contDiffAt_simonCovariantAreaFirstJetDensity
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {U : Set E} (hU : IsOpen U) (h₀ : (0 : E) ∈ U)
    (v : E → NormalSection Γ) (hv₀ : v 0 = 0) (hk : k = l + 1) (i : Fin A.count)
    (hDirection : ContDiffOn ℝ ∞
      (fun z : E × Vec l => linkDirection (v z.1) (A.param i z.2)) (U ×ˢ (A.param i).source))
    (hTransport : ContDiffOn ℝ ∞
      (fun z : E × Vec l => linkPolarNormalTransportAt (v z.1) (A.param i z.2))
      (U ×ˢ (A.param i).source))
    {x : Vec l} (hx : x ∈ (A.param i).source) :
    ContDiffAt ℝ ∞ (fun z : Vec l × SimonAreaFirstJet E n d l =>
      simonCovariantAreaFirstJetDensity A v hk i z.1 z.2) (x,0) := by
  let Z := Vec l × SimonAreaFirstJet E n d l
  let z₀ : Z := (x,0)
  let βx (z : Z) := (z.2.1,z.1)
  let θ (p : E × Vec l) := linkDirection (v p.1) (A.param i p.2)
  let P (p : E × Vec l) := linkPolarNormalTransportAt (v p.1) (A.param i p.2)
  let N (p : Vec l) := (sphericalNormalFiber Γ (A.param i p)).starProjection
  let w (z : Z) := (fderiv ℝ N z.1).flip z.2.2.2.2.1 + z.2.2.2.2.2.2
  have hO := hU.prod (A.param i).open_source
  have hβx : ContDiffAt ℝ ∞ βx z₀ := contDiffAt_snd.fst.prodMk contDiffAt_fst
  have hz : βx z₀ ∈ U ×ˢ (A.param i).source := ⟨h₀,hx⟩
  have hβN := hO.mem_nhds hz
  have hθ : ContDiffAt ℝ ∞ (θ ∘ βx) z₀ :=
    (hDirection.contDiffAt hβN).comp z₀ hβx
  have hP : ContDiffAt ℝ ∞ (P ∘ βx) z₀ :=
    (hTransport.contDiffAt hβN).comp z₀ hβx
  have hθB := ((contDiffOn_labelPartial hO hDirection).contDiffAt hβN).comp z₀ hβx
  have hθX := ((contDiffOn_angularPartial hO hDirection).contDiffAt hβN).comp z₀ hβx
  have hPB := ((contDiffOn_labelPartial hO hTransport).contDiffAt hβN).comp z₀ hβx
  have hPX := ((contDiffOn_angularPartial hO hTransport).contDiffAt hβN).comp z₀ hβx
  have hN : ContDiffAt ℝ ∞ N x :=
    contDiffAt_infty.mpr (fun m => A.contDiffAt_sphericalNormalProjection hsphere hx m)
  have hDN : ContDiffAt ℝ ∞ (fun z : Z => fderiv ℝ N z.1) z₀ :=
    (hN.fderiv_right (m := ∞) (by simp)).comp z₀ contDiffAt_fst
  have hq : ContDiffAt ℝ ∞ (fun z : Z => z.2.2.2.2.1) z₀ := by fun_prop
  have hw (ξ : Vec l) : ContDiffAt ℝ ∞ (fun z => w z ξ) z₀ := by
    have hc : ContDiffAt ℝ ∞ (fun z : Z => (fderiv ℝ N z.1) ξ) z₀ :=
      hDN.clm_apply contDiffAt_const
    have hς : ContDiffAt ℝ ∞ (fun z : Z => z.2.2.2.2.2.2 ξ) z₀ := by fun_prop
    exact (hc.clm_apply hq).add hς
  let frame (z : Z) := simonSliceEuclideanJetFrame A v hk i z.1 z.2.1 z.2.2.1 z.2.2.2.1
    z.2.2.2.2.1 z.2.2.2.2.2.1 (w z)
  have hf (j : Fin (k+n)) : ContDiffAt ℝ ∞ (fun z => frame z j) z₀ := by
    let u := simonEuclideanChartCoords n hk (EuclideanSpace.single j 1)
    have ha : ContDiffAt ℝ ∞ (fun z : Z => z.2.2.1 u.1) z₀ := by fun_prop
    have ht : ContDiffAt ℝ ∞ (fun z : Z => z.2.2.2.1 u.1) z₀ := by fun_prop
    have hh : ContDiffAt ℝ ∞ (fun z : Z => z.2.2.2.2.2.1 u.1) z₀ := by fun_prop
    have hbase := ((((ha.add (hθ.const_smul u.1.1)).add (hθB.clm_apply ht)).add
      ((hPB.clm_apply ht).clm_apply hq)).add (hP.clm_apply hh)).prodMk
      (contDiffAt_const (c := u.1.2))
    have hang := (((hθX.clm_apply (contDiffAt_const (c := u.2))).add
      ((hPX.clm_apply (contDiffAt_const (c := u.2))).clm_apply hq)).add
      (hP.clm_apply (hw u.2))).prodMk (contDiffAt_const (c := (0 : Vec n)))
    exact (splitCoords d n).symm.toContinuousLinearMap.contDiff.contDiffAt.comp z₀ (hbase.add hang)
  have hdet := contDiffAt_gram_det_of_columns hf
  have hpos : 0 < (Matrix.gram ℝ (frame z₀)).det := by
    change 0 < (Matrix.gram ℝ (simonSliceEuclideanJetFrame A v hk i x (0 : E)
      (0 : Point n →L[ℝ] Vec d) 0 0 0 ((fderiv ℝ N x).flip 0 + 0))).det
    rw [map_zero,add_zero]
    exact det_gram_simonSliceEuclideanJetFrame_zero_pos hsphere v hv₀ n hk i hx
  let ref (a : Fin l) (y : Vec l) := linkChartVector (A.param i) a y
  have href (a : Fin l) : ContDiffAt ℝ ∞ (ref a) x := by
    have hparam : ContDiffAt ℝ ∞ (fun y => (A.param i y).val) x :=
      contDiffAt_infty.mpr (fun m =>
        (A.smooth_param i m).contDiffAt ((A.param i).open_source.mem_nhds hx))
    exact (hparam.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hg : ContDiffAt ℝ ∞ (fun y => (linkChartMetric (A.param i) y).det) x :=
    contDiffAt_gram_det_of_columns href
  have hgpos : 0 < (linkChartMetric (A.param i) x).det :=
    (A.posDef_chartMetric hx).det_pos
  have hsqrt : ContDiffAt ℝ ∞ (fun z : Z => Real.sqrt (linkChartMetric (A.param i) z.1).det) z₀ :=
    (hg.sqrt hgpos.ne').comp z₀ (f := Prod.fst) contDiffAt_fst
  exact (hdet.sqrt hpos.ne').div hsqrt (Real.sqrt_pos.mpr hgpos).ne'

/-- The area-covector Taylor remainder has a common ball and common
quadratic increment constant on a set of angular parameters. -/
def HasUniformQuadraticAreaCovectorRemainder {P X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (K : Set P) (e : P → X → ℝ) : Prop :=
  let J := fun x => fderiv ℝ (e x)
  let R := fun x a => J x a - J x 0 - fderiv ℝ (J x) 0 a
  ∃ M : ℝ, 0 ≤ M ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ a b : X,
    ‖a‖ < δ → ‖b‖ < δ → ‖R x a - R x b‖ ≤ M * max ‖a‖ ‖b‖ * ‖a-b‖

private theorem hasUniformQuadraticAreaCovectorRemainder_of_contDiffAt
    {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set P} (hK : IsCompact K)
    (e : P → X → ℝ) (he : ∀ x ∈ K, ContDiffAt ℝ 3 (fun z : P × X => e z.1 z.2) (x,0)) :
    HasUniformQuadraticAreaCovectorRemainder K e :=
  exists_uniform_covector_taylorIncrement_bound hK (fun z : P × X => e z.1 z.2) he

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2400000 in
/-- The area-covector bound for the normalized family holds on one jet ball
across the entire fixed angular chart core. The radius and constant may
depend on the chart core and the spine dimension. -/
theorem exists_normalizedMinimalLinkFamily_uniformAreaCovectorTaylor
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hk : k = l + 1)
    (hmin : is_minimal_spherical_link A) (hα : 0 < α) (hα₁ : α < 1)
    (hint : DegreeOneIntegrable A k) :
    let E := ↥(linkDegreeOneSubspace A k)
    ∃ (V : E → linkNormalHolderHeightSpace C α) (ρ : ℝ),
    let U : Set E := ball 0 ρ
    let v := fun b => holderHeightSection C (V b)
    0 < ρ ∧ v 0 = 0 ∧ HasFDerivAt V (linkDegreeOneHolderInclusion C hsphere k hα₁.le) 0 ∧
    (∀ b ∈ U, holderHeightDegreeOneL C hα₁.le k (V b) = b ∧ isC2MinimalLinkGraph A (v b)) ∧
    (∀ chart : NormalizedLinkChart A k, ∃ O : Set E, IsOpen O ∧ 0 ∈ O ∧ O ⊆ chart.domain ∧
      O ⊆ U ∧ ∀ b : chart.domain, b.val ∈ O → (chart.height b).val = v b.val) ∧
    ∀ (n : ℕ) (j : Fin C.count),
      HasUniformQuadraticAreaCovectorRemainder (C.curvatureChartCore j)
        (simonCovariantAreaFirstJetDensity (n := n) A v hk (C.index j)) := by
  intro E
  obtain ⟨V,ρ,hρ,hzero,hderiv,hfamily,_,hJoint,hmatch⟩ :=
    exists_analytic_minimalLinkFamily_identifying_normalizedCharts C hsphere hk hmin hα hα₁ hint
  refine ⟨V,ρ,hρ,hzero,hderiv,hfamily,hmatch,?_⟩
  intro n j
  let v (b : E) := holderHeightSection C (V b)
  let e (x : Vec l) (a : SimonAreaFirstJet E n d l) :=
    simonCovariantAreaFirstJetDensity A v hk (C.index j) x a
  have hsrc : C.curvatureChartCore j ⊆ (A.param (C.index j)).source :=
    (closedBall_subset_closedBall (by linarith only [(C.good j).1])).trans (C.good j).2
  have he (x : Vec l) (hx : x ∈ C.curvatureChartCore j) :
      ContDiffAt ℝ 3 (fun z : Vec l × SimonAreaFirstJet E n d l => e z.1 z.2) (x,0) :=
    (contDiffAt_simonCovariantAreaFirstJetDensity hsphere isOpen_ball (mem_ball_self hρ)
      v hzero hk (C.index j) (hJoint (C.index j)).1 (hJoint (C.index j)).2
      (hsrc hx)).of_le (by simp)
  have hc : IsCompact (C.curvatureChartCore j) := isCompact_closedBall _ _
  exact hasUniformQuadraticAreaCovectorRemainder_of_contDiffAt hc e he

/-- Every member of a chart cover has the same area-covector Taylor
constant and jet radius. -/
def HasUniformQuadraticAreaCovectorRemainderOnCover {ι P X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (K : ι → Set P) (e : ι → P → X → ℝ) : Prop :=
  let J := fun i x => fderiv ℝ (e i x)
  let R := fun i x a => J i x a - J i x 0 - fderiv ℝ (J i x) 0 a
  ∃ M : ℝ, 0 ≤ M ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ i, ∀ x ∈ K i, ∀ a b : X,
    ‖a‖ < δ → ‖b‖ < δ → ‖R i x a - R i x b‖ ≤ M * max ‖a‖ ‖b‖ * ‖a-b‖

/-- Uniform Taylor bounds on individual members of a finite cover can use
common constants across the cover. -/
theorem HasUniformQuadraticAreaCovectorRemainder.on_finite_cover {ι P X : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {K : ι → Set P} {e : ι → P → X → ℝ}
    (h : ∀ i, HasUniformQuadraticAreaCovectorRemainder (K i) (e i)) :
    HasUniformQuadraticAreaCovectorRemainderOnCover K e := by
  classical
  unfold HasUniformQuadraticAreaCovectorRemainderOnCover
  intro J R
  change ∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K i, ∀ a b : X,
    ‖a‖ < δ → ‖b‖ < δ → ‖R i x a - R i x b‖ ≤ M * max ‖a‖ ‖b‖ * ‖a-b‖ at h
  choose M hM δ hδ hbound using h
  have hsmall : (⋂ i, ball (0 : X) (δ i)) ∈ 𝓝 (0 : X) :=
    Filter.iInter_mem.mpr fun i => Metric.ball_mem_nhds _ (hδ i)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hsmall
  have hδr (i : ι) (x : X) (hx : ‖x‖ < r) : ‖x‖ < δ i :=
    mem_ball_zero_iff.mp (Set.mem_iInter.mp (hsub (mem_ball_zero_iff.mpr hx)) i)
  refine ⟨∑ i, M i, Finset.sum_nonneg (fun i _ => hM i), r, hr, ?_⟩
  intro i x hx a b ha hb
  have hle : M i ≤ ∑ j, M j := Finset.single_le_sum (fun j _ => hM j) (Finset.mem_univ i)
  exact (hbound i x hx a b (hδr i a ha) (hδr i b hb)).trans <|
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle ((norm_nonneg a).trans (le_max_left _ _))) (norm_nonneg _)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2400000 in
/-- For each fixed spine dimension, the same normalized family has one jet
ball and one quadratic increment bound across its finite angular cover. -/
theorem exists_normalizedMinimalLinkFamily_coverUniformAreaCovectorTaylor
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hk : k = l + 1)
    (hmin : is_minimal_spherical_link A) (hα : 0 < α) (hα₁ : α < 1)
    (hint : DegreeOneIntegrable A k) :
    let E := ↥(linkDegreeOneSubspace A k)
    ∃ (V : E → linkNormalHolderHeightSpace C α) (ρ : ℝ),
    let U : Set E := ball 0 ρ
    let v := fun b => holderHeightSection C (V b)
    0 < ρ ∧ v 0 = 0 ∧ HasFDerivAt V (linkDegreeOneHolderInclusion C hsphere k hα₁.le) 0 ∧
    (∀ b ∈ U, holderHeightDegreeOneL C hα₁.le k (V b) = b ∧ isC2MinimalLinkGraph A (v b)) ∧
    (∀ chart : NormalizedLinkChart A k, ∃ O : Set E, IsOpen O ∧ 0 ∈ O ∧ O ⊆ chart.domain ∧
      O ⊆ U ∧ ∀ b : chart.domain, b.val ∈ O → (chart.height b).val = v b.val) ∧
    ∀ n : ℕ, HasUniformQuadraticAreaCovectorRemainderOnCover C.curvatureChartCore
      (fun j => simonCovariantAreaFirstJetDensity (n := n) A v hk (C.index j)) := by
  intro E
  obtain ⟨V,ρ,hρ,hzero,hderiv,hfamily,hmatch,hbound⟩ :=
    exists_normalizedMinimalLinkFamily_uniformAreaCovectorTaylor C hsphere hk hmin hα hα₁ hint
  exact ⟨V,ρ,hρ,hzero,hderiv,hfamily,hmatch,
    fun n => HasUniformQuadraticAreaCovectorRemainder.on_finite_cover (hbound n)⟩

end Schauder.Analyticity
