import Schauder.Geometry.Link.Sobolev.LinkSobolevRestriction
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables

/-! The spectral gap and the shifted Jacobi graph on smooth link eigenmodes. -/

namespace Schauder

open MeasureTheory Bundle Set
open scoped InnerProductSpace ContDiff Topology Manifold BigOperators
open Filter

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {k : ℕ}

/-- A high eigenjet, and hence every vector in their closed span, is an
order-zero Sobolev jet. -/
theorem superlinearSubspace_le_linkSobolevSubspace (A : LinkAtlas l Γ) (k : ℕ) :
    superlinearSubspace A k ≤ linkSobolevSubspace A 0 := by
  unfold superlinearSubspace
  apply Submodule.topologicalClosure_minimal _ _ isClosed_closure
  apply Submodule.span_le.mpr
  rintro v ⟨μ, _, u, _, hjet⟩
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span
    (show v ∈ smoothLinkJets A 0 from ⟨u, hjet⟩))

/-- The projection-based high-block condition is equivalent to membership of
the restricted value jet in the high eigenspan. -/
theorem is_superlinear_section_iff {s : ℕ} (u : LinkSobolev A s) :
    is_superlinear_section A k u ↔ lowerLinkJet A (Nat.zero_le s) u ∈ superlinearSubspace A k := by
  let S := superlinearSubspace A k
  let _ : CompleteSpace S := (isClosed_closure : IsClosed (S : Set (LinkJetL2 A 0))).completeSpace_coe
  exact S.starProjection_eq_self_iff

/-- The positive indicial exponent attached to a nonzero high eigenmode. -/
private theorem exists_superlinearExponent_of_eigenjet {μ : ℝ}
    (hμ : (k : ℝ) - 1 < μ) {v : LinkJetL2 A 0}
    (hv : v ∈ linkEigenJets A μ) (hv₀ : v ≠ 0) :
    ∃ γ ∈ superlinearExponents A k, γ * (γ + k) = μ - ((k : ℝ) - 1) := by
  let a := μ - ((k : ℝ) - 1)
  let D := (k : ℝ) ^ 2 + 4 * a
  have ha : 0 < a := sub_pos.mpr hμ
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hs : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hD
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hks : (k : ℝ) < Real.sqrt D := by
    by_contra! h
    have hsq : (Real.sqrt D) ^ 2 ≤ (k : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    dsimp [D] at hs
    linarith
  let γ := (Real.sqrt D - k) / 2
  have hγ : 0 < γ := div_pos (sub_pos.mpr hks) (by norm_num)
  have hroot : γ * (γ + k) = a := by
    dsimp [γ, D] at ⊢ hs
    nlinarith only [hs]
  exact ⟨γ, ⟨hγ, μ, hμ, ⟨v, hv, hv₀⟩, hroot⟩, hroot⟩

/-- The manuscript's indicial minimum yields the bottom positive shifted
Jacobi eigenvalue on the high block. -/
theorem isLeast_shifted_link_eigenvalue {αsp : ℝ} (hsp : is_spectral_exponent A k αsp) :
    IsLeast
      {a : ℝ | ∃ μ : ℝ, (k : ℝ) - 1 < μ ∧
        (∃ v ∈ linkEigenJets A μ, v ≠ 0) ∧ a = μ - ((k : ℝ) - 1)}
      (αsp * (αsp + k)) := by
  obtain ⟨hα, μ, hμ, hex, heq⟩ := hsp.1
  refine ⟨⟨μ, hμ, hex, heq⟩, ?_⟩
  rintro a ⟨μ', hμ', ⟨v, hv, hv₀⟩, ha⟩
  obtain ⟨γ, hmem, hroot⟩ := exists_superlinearExponent_of_eigenjet hμ' hv hv₀
  have hαγ := hsp.2 hmem
  rw [ha, ← hroot]
  exact (mul_le_mul_of_nonneg_right hαγ (add_nonneg hα.le (Nat.cast_nonneg k))).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left hαγ _) hmem.1.le)

private theorem weightedJetComponent_of_mem_cell {s : ℕ} (u : SmoothNormalSection A)
    {t : LinkJetIndex A s} {p : Vec l} (hp : p ∈ A.integrationCell t.2.1) :
    weightedJetComponent A u t p =
      Real.sqrt (Real.sqrt (linkChartMetric (A.param t.2.1) p).det) •
        linkFrameJet (A.param t.2.1) u.val t.1.val t.2.2 p := by
  unfold weightedJetComponent
  rw [Set.indicator_of_mem hp]

private theorem linkFrameJet_zero (x : Vec l → Γ) (u : NormalSection Γ)
    (p : Vec l) (a : Fin 0 → Fin d) :
    linkFrameJet x u 0 a p = (u (x p)).val := by
  simp [linkFrameJet, linkChartJet]

/-- The weighted order-zero value and the stored order-two tensor of a smooth
eigenmode obey the shifted Jacobi graph with the exact shifted eigenvalue. -/
theorem has_shifted_jacobi_value_smooth_eigenjet {r s : ℕ} (hr : 2 ≤ r)
    {μ : ℝ} (u : SmoothNormalSection A) (hu : satisfies_link_eigen_equation A μ u)
    (u₂ : LinkSobolev A r) (u₀ : LinkSobolev A s)
    (hu₂ : ∀ t : LinkJetIndex A r, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (u₂.val t) p = weightedJetComponent A u t p)
    (hu₀ : ∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (u₀.val t) p = weightedJetComponent A u t p) :
    has_shifted_jacobi_value A k hr u₂ ((μ - ((k : ℝ) - 1)) • u₀) := by
  intro i
  let t₂ : Fin d → LinkJetIndex A r := fun a => ⟨⟨2, by omega⟩, i, fun _ => a⟩
  let t₀ : LinkJetIndex A r := ⟨⟨0, Nat.zero_lt_succ r⟩, i, Fin.elim0⟩
  let t₁ : LinkJetIndex A s := ⟨⟨0, Nat.zero_lt_succ s⟩, i, Fin.elim0⟩
  have h₂ := ae_all_iff.mpr (fun a : Fin d => hu₂ (t₂ a))
  have hmul : ∀ᵐ p ∂(volume : Measure (Vec l)),
      ((((μ - ((k : ℝ) - 1)) • u₀ : LinkSobolev A s).val) t₁) p =
        (μ - ((k : ℝ) - 1)) • (u₀.val t₁) p := Lp.coeFn_smul _ _
  filter_upwards [h₂, hu₂ t₀, hu₀ t₁, hmul] with p hp₂ hp₀ hp₁ hpmul
  intro hp
  let x := A.param i
  let w := Real.sqrt (Real.sqrt (linkChartMetric x p).det)
  let b := (u.val (x p)).val
  have hv₀ : (u₂.val t₀) p = w • b :=
    (hp₀.trans (weightedJetComponent_of_mem_cell u hp)).trans
      (congrArg (w • ·) (linkFrameJet_zero x u.val p Fin.elim0))
  have hv₁ : (u₀.val t₁) p = w • b :=
    (hp₁.trans (weightedJetComponent_of_mem_cell u hp)).trans
      (congrArg (w • ·) (linkFrameJet_zero x u.val p Fin.elim0))
  have hv₂ (a : Fin d) : (u₂.val (t₂ a)) p = w • linkFrameJet x u.val 2 (fun _ => a) p :=
    (hp₂ a).trans (weightedJetComponent_of_mem_cell u hp)
  let B : Fin d → Fin d → Vec d := linkSecondFormFrame A i ⟨p, hp.1⟩
  change ((((μ - ((k : ℝ) - 1)) • u₀ : LinkSobolev A s).val) t₁) p =
    -(∑ a, (u₂.val (t₂ a)) p) - (∑ a, ∑ j, ⟪B a j, (u₂.val t₀) p⟫_ℝ • B a j) -
      ((k : ℝ) - 1) • (u₂.val t₀) p
  rw [hpmul, hv₁, hv₀]
  simp_rw [hv₂, real_inner_smul_right, mul_smul, ← Finset.smul_sum, ← smul_neg, ← smul_sub]
  have he := hu i ⟨p, hp.1⟩
  change -(∑ a, linkFrameJet x u.val 2 (fun _ => a) p +
    ∑ a, ∑ j, ⟪B a j, b⟫_ℝ • B a j) = μ • b at he
  calc
    (μ - ((k : ℝ) - 1)) • w • b = w • (μ • b - ((k : ℝ) - 1) • b) := by
      rw [smul_comm (μ - ((k : ℝ) - 1)), sub_smul]
    _ = _ := by
      rw [← he, smul_sub, smul_comm w ((k : ℝ) - 1)]
      congr 2
      abel

/-- The induced link metric is positive definite in every regular chart. -/
theorem LinkAtlas.posDef_chartMetric (A : LinkAtlas l Γ) {i : Fin A.count}
    {p : Vec l} (hp : p ∈ (A.param i).source) :
    (linkChartMetric (A.param i) p).PosDef := by
  let L := fderiv ℝ (fun q : Vec l => ((A.param i) q).val) p
  have hL : Function.Injective L := A.regular_param i p hp
  have h_ind : LinearIndependent ℝ (linkChartVector (A.param i) · p) := by
    have h := (EuclideanSpace.basisFun (Fin l) ℝ).toBasis.linearIndependent.map' L.toLinearMap
      (LinearMap.ker_eq_bot.mpr hL)
    simp only [Function.comp_def, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] at h
    exact h
  exact Matrix.posDef_gram_of_linearIndependent h_ind

/-- The weight in the chart jet construction is strictly positive on
the chart source. -/
theorem LinkAtlas.chartJetWeight_pos (A : LinkAtlas l Γ) {i : Fin A.count}
    {p : Vec l} (hp : p ∈ (A.param i).source) :
    0 < Real.sqrt (Real.sqrt (linkChartMetric (A.param i) p).det) :=
  Real.sqrt_pos.2 (Real.sqrt_pos.2 (A.posDef_chartMetric hp).det_pos)

/-- Transition functions of a regular link atlas are smooth on their
overlap. A linear left inverse of the embedded chart differential reduces
the claim to the inverse function theorem in equal dimensions. -/
theorem LinkAtlas.contDiffAt_transition (A : LinkAtlas l Γ) {i j : Fin A.count}
    {p : Vec l} (hi : p ∈ (A.param i).source)
    (hj : (A.param i) p ∈ (A.param j).target) (m : ℕ) :
    ContDiffAt ℝ m (fun q => (A.param j).symm ((A.param i) q)) p := by
  let x := A.param i
  let z := A.param j
  let y := z.symm (x p)
  let f (t : Vec l) := (z t).val
  have hy : y ∈ z.source := z.map_target hj
  have hJ : Function.Injective (fderiv ℝ f y) := A.regular_param j y hy
  let J := (fderiv ℝ f y).toLinearMap
  let L := (J.leftInverse).toContinuousLinearMap
  have hL (t : Vec l) : L (fderiv ℝ f y t) = t :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hJ) t
  have hf : ContDiffAt ℝ (m + 1 : ℕ) f y :=
    (A.smooth_param j (m + 1)).contDiffAt (z.open_source.mem_nhds hy)
  let g : Vec l → Vec l := L ∘ f
  have hg : ContDiffAt ℝ (m + 1 : ℕ) g y := L.contDiff.contDiffAt.comp y hf
  have hD : HasFDerivAt g ((ContinuousLinearEquiv.refl ℝ (Vec l)).toContinuousLinearMap) y := by
    convert L.hasFDerivAt.comp y
      (hf.differentiableAt (by exact_mod_cast (Nat.succ_ne_zero m))).hasFDerivAt using 1
    apply ContinuousLinearMap.ext
    intro t
    exact (hL t).symm
  have hm : ((m + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
  let e := hg.toOpenPartialHomeomorph g hD hm
  have he_source : y ∈ e.source := hg.mem_toOpenPartialHomeomorph_source hD hm
  have hge : e.symm = hg.localInverse hD hm := rfl
  have hx : ContDiffAt ℝ (m + 1 : ℕ) (fun q => (x q).val) p :=
    (A.smooth_param i (m + 1)).contDiffAt (x.open_source.mem_nhds hi)
  have hz : z y = x p := z.right_inv hj
  have hcd : ContDiffAt ℝ (m + 1 : ℕ) (fun q => e.symm (L (x q).val)) p := by
    have hinv : ContDiffAt ℝ (m + 1 : ℕ) e.symm (g y) := hge ▸ hg.to_localInverse hD hm
    have hgy : g y = L (x p).val := congrArg (fun a : Γ => L a.val) hz
    rw [hgy] at hinv
    exact hinv.comp p (L.contDiff.contDiffAt.comp p hx)
  apply (hcd.of_le (by exact_mod_cast (Nat.le_succ m))).congr_of_eventuallyEq
  have hc : ContinuousAt (fun q => z.symm (x q)) p :=
    (z.continuousAt_symm hj).comp (x.continuousAt hi)
  have hmem : ∀ᶠ q in 𝓝 p, z.symm (x q) ∈ e.source :=
    hc (e.open_source.mem_nhds he_source)
  have htarget : ∀ᶠ q in 𝓝 p, x q ∈ z.target :=
    x.continuousAt hi (z.open_target.mem_nhds hj)
  filter_upwards [hmem, htarget] with q hqe hqz
  have hgeq : e (z.symm (x q)) = L (x q).val :=
    congrArg (fun a : Γ => L a.val) (z.right_inv hqz)
  rw [← hgeq, e.left_inv hqe]

/-- Use the inverse parametrizations of the link atlas as manifold charts. -/
@[instance_reducible]
def LinkAtlas.chartedSpace (A : LinkAtlas l Γ) : ChartedSpace (Vec l) Γ where
  atlas := Set.range fun i => (A.param i).symm
  chartAt p := (A.param (A.covers p).choose).symm
  mem_chart_source p := (A.covers p).choose_spec
  chart_mem_atlas p := ⟨(A.covers p).choose, rfl⟩

/-- The regular link atlas determines a smooth boundaryless manifold
structure in its given subspace topology. -/
theorem LinkAtlas.isManifold (A : LinkAtlas l Γ) :
    letI := A.chartedSpace
    IsManifold (𝓘(ℝ, Vec l)) ∞ Γ := by
  let _ := A.chartedSpace
  apply isManifold_of_contDiffOn
  rintro e e' ⟨i, rfl⟩ ⟨j, rfl⟩
  apply contDiffOn_infty.mpr
  intro m p hp
  have hp' : p ∈ (A.param i).source ∧ (A.param i) p ∈ (A.param j).target := hp.1
  exact (A.contDiffAt_transition hp'.1 hp'.2 m).contDiffWithinAt

/-- The inclusion of the link into its ambient Euclidean space is smooth
in the manifold structure from the regular parametrizations. -/
theorem LinkAtlas.contMDiff_subtype_val (A : LinkAtlas l Γ) :
    letI := A.chartedSpace
    ContMDiff (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec d)) ∞ (Subtype.val : Γ → Vec d) := by
  let _ := A.chartedSpace
  intro θ
  let i := (A.covers θ).choose
  let p := (A.param i).symm θ
  have hp : p ∈ (A.param i).source := (A.param i).map_target (A.covers θ).choose_spec
  apply contMDiffAt_iff.mpr
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  change ContDiffWithinAt ℝ ∞ (fun q : Vec l => ((A.param i) q).val) _ p
  apply ContDiffAt.contDiffWithinAt
  exact contDiffAt_infty.mpr
    (fun m => (A.smooth_param i m).contDiffAt ((A.param i).open_source.mem_nhds hp))

/-- The inclusion has injective manifold derivative at every link point,
so the ambient Euclidean metric pulls back to a positive metric on the link. -/
theorem LinkAtlas.injective_mfderiv_subtype_val (A : LinkAtlas l Γ) (θ : Γ) :
    letI := A.chartedSpace
    Function.Injective (mfderiv (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec d)) (Subtype.val : Γ → Vec d) θ) := by
  let _ := A.chartedSpace
  let i := (A.covers θ).choose
  let p := (A.param i).symm θ
  have hp : p ∈ (A.param i).source := (A.param i).map_target (A.covers θ).choose_spec
  let f (q : Vec l) := ((A.param i) q).val
  have hf : DifferentiableAt ℝ f p :=
    ((A.smooth_param i 1).contDiffAt ((A.param i).open_source.mem_nhds hp)).differentiableAt
      (by norm_num)
  have hD : HasMFDerivAt (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec d)) (Subtype.val : Γ → Vec d) θ
      (fderiv ℝ f p) := by
    refine ⟨continuous_subtype_val.continuousAt, ?_⟩
    change HasFDerivWithinAt f (fderiv ℝ f p) _ p
    exact hf.hasFDerivAt.hasFDerivWithinAt
  rw [hD.mfderiv]
  exact A.regular_param i p hp

/-- Each regular parametrization is smooth into the link manifold. -/
theorem LinkAtlas.contMDiffAt_param (A : LinkAtlas l Γ) {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source) :
    letI := A.chartedSpace
    ContMDiffAt (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec l)) ∞ (A.param i) p := by
  let _ := A.chartedSpace
  let j := (A.covers ((A.param i) p)).choose
  have hj : (A.param i) p ∈ (A.param j).target := (A.covers ((A.param i) p)).choose_spec
  apply contMDiffAt_iff.mpr
  refine ⟨(A.param i).continuousAt hp, ?_⟩
  change ContDiffWithinAt ℝ ∞ (fun q => (A.param j).symm ((A.param i) q)) _ p
  exact (contDiffAt_infty.mpr (A.contDiffAt_transition hp hj)).contDiffWithinAt

/-- The Riemannian metric induced from the Euclidean metric of the ambient space. -/
def LinkAtlas.inducedMetric (A : LinkAtlas l Γ) :
    letI := A.chartedSpace
    letI := A.isManifold
    ContMDiffRiemannianMetric (𝓘(ℝ, Vec l)) ∞ (Vec l)
      (fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ) := by
  let _ := A.chartedSpace
  let _ := A.isManifold
  let g := riemannianMetricVectorSpace (Vec d)
  let gSmooth : ContMDiffRiemannianMetric (𝓘(ℝ, Vec d)) ∞ (Vec d)
      (fun x : Vec d => TangentSpace (𝓘(ℝ, Vec d)) x) :=
    { g with contMDiff := g.contMDiff.of_le le_top }
  exact gSmooth.pullback (Subtype.val : Γ → Vec d)
    (by simpa only [ENat.coe_top_add_one] using A.contMDiff_subtype_val)
    A.injective_mfderiv_subtype_val

/-- Evaluating the induced metric on the coordinate tangent vectors in any
regular chart gives exactly the matrix used to weight the geometric jets. -/
theorem LinkAtlas.inducedMetric_chart (A : LinkAtlas l Γ) {i : Fin A.count}
    {p : Vec l} (hp : p ∈ (A.param i).source) (a b : Fin l) :
    letI := A.chartedSpace
    letI := A.isManifold
    let D := mfderiv (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec l)) (A.param i) p
    A.inducedMetric.inner ((A.param i) p)
      (D (EuclideanSpace.single a 1)) (D (EuclideanSpace.single b 1)) =
        linkChartMetric (A.param i) p a b := by
  let _ := A.chartedSpace
  let _ := A.isManifold
  let I := 𝓘(ℝ, Vec l)
  let J := 𝓘(ℝ, Vec d)
  let D := mfderiv I I (A.param i) p
  let inclusion := (Subtype.val : Γ → Vec d)
  let D' := mfderiv I J inclusion ((A.param i) p)
  have hcomp := mfderiv_comp p
    ((A.contMDiff_subtype_val ((A.param i) p)).mdifferentiableAt (by simp))
    ((A.contMDiffAt_param hp).mdifferentiableAt (by simp))
  have hvec (j : Fin l) : D' (D (EuclideanSpace.single j 1)) =
      linkChartVector (A.param i) j p := by
    change (D'.comp D) (EuclideanSpace.single j 1) = _
    rw [← hcomp, mfderiv_eq_fderiv]
    rfl
  change ⟪D' (D (EuclideanSpace.single a 1)), D' (D (EuclideanSpace.single b 1))⟫_ℝ = _
  rw [hvec a, hvec b]
  rfl

/-- The Riemannian volume of the link with its induced metric. -/
def LinkAtlas.riemannianVolume (A : LinkAtlas l Γ) : Measure Γ := by
  let _ := A.chartedSpace
  let _ := A.isManifold
  let _ : RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ) :=
    ⟨A.inducedMetric.toRiemannianMetric⟩
  let _ := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, Vec l)) (n := ∞) (F := Vec l)
    (V := fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ)
  exact TauCeti.riemannianVolume (𝓘(ℝ, Vec l)) Γ

private theorem LinkAtlas.isFiniteMeasure_riemannianVolume (A : LinkAtlas l Γ) :
    IsFiniteMeasure A.riemannianVolume := by
  let _ := A.chartedSpace
  let _ := A.isManifold
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let _ : RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ) :=
    ⟨A.inducedMetric.toRiemannianMetric⟩
  let _ := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, Vec l)) (n := ∞) (F := Vec l)
    (V := fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ)
  change IsFiniteMeasure (TauCeti.riemannianVolume (𝓘(ℝ, Vec l)) Γ)
  infer_instance

/-- The induced volume in an atlas chart has density given by the square
root of the determinant of its chart metric. -/
theorem LinkAtlas.setIntegral_riemannianVolume_param_image
    (A : LinkAtlas l Γ) {i : Fin A.count} {S : Set (Vec l)} (hS : MeasurableSet S)
    (hsub : S ⊆ (A.param i).source) (φ : Γ → ℝ) :
    ∫ θ in (A.param i) '' S, φ θ ∂A.riemannianVolume =
      ∫ p in S, Real.sqrt (linkChartMetric (A.param i) p).det * φ ((A.param i) p) := by
  let _ := A.chartedSpace
  let _ := A.isManifold
  let _ : RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ) :=
    ⟨A.inducedMetric.toRiemannianMetric⟩
  let _ := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, Vec l)) (n := ∞) (F := Vec l)
    (V := fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ)
  let b := EuclideanSpace.basisFun (Fin l) ℝ
  have hDiff : ∀ p ∈ S, MDifferentiableAt (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec l)) (A.param i) p :=
    fun _ hp => (A.contMDiffAt_param (hsub hp)).mdifferentiableAt (by simp)
  have h := b.toBasis.setIntegral_riemannianVolume_image_of_injOn
    (I := 𝓘(ℝ, Vec l)) rfl hS ((A.param i).injOn.mono hsub) hDiff φ
  change ∫ θ in (A.param i) '' S, φ θ ∂TauCeti.riemannianVolume (𝓘(ℝ, Vec l)) Γ = _
  rw [h, b.addHaar_eq_volume]
  apply setIntegral_congr_fun hS
  intro p hp
  have hGram : Matrix.gram ℝ (fun a => mfderiv (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec l))
      (A.param i) p (b.toBasis a)) = linkChartMetric (A.param i) p := by
    ext a c
    simp only [Matrix.gram_apply, OrthonormalBasis.coe_toBasis, b, EuclideanSpace.basisFun_apply]
    exact A.inducedMetric_chart (hsub hp) a c
  change TauCeti.riemannianJacobian (I := 𝓘(ℝ, Vec l)) b.toBasis (A.param i) p •
    φ ((A.param i) p) = _
  rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram, hGram, smul_eq_mul]

/-- Each integration cell is measurable in its parameter space. -/
theorem LinkAtlas.measurableSet_integrationCell (A : LinkAtlas l Γ) (i : Fin A.count) :
    MeasurableSet (A.integrationCell i) := by
  let U (j : {j : Fin A.count // j < i}) :=
    (A.param i).source ∩ (A.param i) ⁻¹' (A.param j.val).target
  have hU (j : {j : Fin A.count // j < i}) : IsOpen (U j) :=
    (A.param i).isOpen_inter_preimage (A.param j.val).open_target
  have heq : A.integrationCell i = (A.param i).source \ ⋃ j, U j := by
    ext p
    simp only [LinkAtlas.integrationCell, mem_ofPred_eq, Set.mem_sdiff, mem_iUnion, U,
      mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨hp, h⟩
      exact ⟨hp, fun ⟨j, _, hj⟩ => h j.val j.property hj⟩
    · rintro ⟨hp, h⟩
      exact ⟨hp, fun j hj hmem => h ⟨⟨j, hj⟩, hp, hmem⟩⟩
  rw [heq]
  exact (A.param i).open_source.measurableSet.diff (isOpen_iUnion hU).measurableSet

private theorem LinkAtlas.mem_image_integrationCell (A : LinkAtlas l Γ)
    {i : Fin A.count} {θ : Γ} :
    θ ∈ (A.param i) '' A.integrationCell i ↔
      θ ∈ (A.param i).target ∧ ∀ j : Fin A.count, j < i → θ ∉ (A.param j).target := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(A.param i).map_source hp.1, hp.2⟩
  · rintro ⟨hθ, h⟩
    have heq := (A.param i).right_inv hθ
    refine ⟨(A.param i).symm θ, ⟨(A.param i).map_target hθ, ?_⟩, heq⟩
    simpa only [heq] using h

private theorem LinkAtlas.measurableSet_image_integrationCell (A : LinkAtlas l Γ)
    (i : Fin A.count) : MeasurableSet ((A.param i) '' A.integrationCell i) := by
  have heq : (A.param i) '' A.integrationCell i =
      (A.param i).target \ ⋃ j : {j : Fin A.count // j < i}, (A.param j.val).target := by
    ext θ
    rw [A.mem_image_integrationCell]
    simp only [Set.mem_sdiff, mem_iUnion]
    exact and_congr_right fun _ => ⟨fun h ⟨j, hj⟩ => h j.val j.property hj,
      fun h j hj hθ => h ⟨⟨j, hj⟩, hθ⟩⟩
  rw [heq]
  exact (A.param i).open_target.measurableSet.diff
    (isOpen_iUnion fun j : {j : Fin A.count // j < i} => (A.param j.val).open_target).measurableSet

private theorem LinkAtlas.iUnion_image_integrationCell (A : LinkAtlas l Γ) :
    (⋃ i, (A.param i) '' A.integrationCell i) = univ := by
  classical
  apply eq_univ_of_forall
  intro θ
  let S := Finset.univ.filter fun i : Fin A.count => θ ∈ (A.param i).target
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := A.covers θ
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let i := S.min' hS
  refine mem_iUnion.mpr ⟨i, A.mem_image_integrationCell.mpr ⟨?_, ?_⟩⟩
  · exact (Finset.mem_filter.mp (S.min'_mem hS)).2
  · intro j hj hθ
    exact hj.not_ge (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ⟩))

private theorem LinkAtlas.pairwiseDisjoint_image_integrationCell (A : LinkAtlas l Γ) :
    Pairwise (Function.onFun Disjoint (fun i => (A.param i) '' A.integrationCell i)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro θ hi hj
  have hi' := A.mem_image_integrationCell.mp hi
  have hj' := A.mem_image_integrationCell.mp hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact hj'.2 i h hi'.1
  · exact hi'.2 j h hj'.1

private def zeroLinkJetIndexEquiv (A : LinkAtlas l Γ) : LinkJetIndex A 0 ≃ Fin A.count where
  toFun t := t.2.1
  invFun i := ⟨0, i, Fin.elim0⟩
  left_inv := by
    rintro ⟨j, i, a⟩
    have hj : j = 0 := Fin.eq_zero j
    subst j
    have ha : a = Fin.elim0 := funext fun b => b.elim0
    simp [ha]
  right_inv := fun _ => rfl

/-- A smooth order-zero jet has the intrinsic angular L² norm. In the
chart sum, the squared chart weight is precisely the Riemannian density
and the images of the integration cells partition the link. -/
theorem norm_sq_smoothLinkJet_zero (A : LinkAtlas l Γ) (u : SmoothNormalSection A)
    (v : LinkJetL2 A 0)
    (hv : ∀ t : LinkJetIndex A 0, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (v t) p = weightedJetComponent A u t p) :
    ‖v‖ ^ 2 = ∫ θ, ‖(u.val θ).val‖ ^ 2 ∂A.riemannianVolume := by
  let _ := A.chartedSpace
  let _ := A.isManifold
  let _ := A.isFiniteMeasure_riemannianVolume
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let f (θ : Γ) := ‖(u.val θ).val‖ ^ 2
  have hcont : Continuous fun θ => (u.val θ).val := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    obtain ⟨i, hi⟩ := A.covers θ
    apply ((A.param i).continuousAt_iff_continuousAt_comp_right hi).mpr
    exact ((u.property i 0).continuousOn _ ((A.param i).map_target hi)).continuousAt
      ((A.param i).open_source.mem_nhds ((A.param i).map_target hi))
  have hf : Integrable f A.riemannianVolume :=
    (hcont.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  let e := zeroLinkJetIndexEquiv A
  have hi (i : Fin A.count) : ‖v (e.symm i)‖ ^ 2 =
      ∫ θ in (A.param i) '' A.integrationCell i, f θ ∂A.riemannianVolume := by
    have hcell := A.measurableSet_integrationCell i
    rw [A.setIntegral_riemannianVolume_param_image hcell (fun _ h => h.1)]
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    have hEq : (fun p => ‖(v (e.symm i)) p‖ ^ 2) =ᵐ[volume]
        (A.integrationCell i).indicator
          (fun p => Real.sqrt (linkChartMetric (A.param i) p).det * f ((A.param i) p)) := by
      filter_upwards [hv (e.symm i)] with p hp
      rw [hp]
      change ‖(A.integrationCell i).indicator
        (fun q => Real.sqrt (Real.sqrt (linkChartMetric (A.param i) q).det) •
          linkFrameJet (A.param i) u.val 0 Fin.elim0 q) p‖ ^ 2 = _
      by_cases hm : p ∈ A.integrationCell i
      · simp only [indicator_of_mem hm, linkFrameJet_zero, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), f]
      · simp only [indicator_of_notMem hm, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact (integral_congr_ae hEq).trans (integral_indicator hcell)
  calc
    ‖v‖ ^ 2 = ∑ t, ‖v t‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ v
    _ = ∑ i, ‖v (e.symm i)‖ ^ 2 :=
      Fintype.sum_equiv e _ _ (fun t => by rw [e.symm_apply_apply])
    _ = ∑ i, ∫ θ in (A.param i) '' A.integrationCell i, f θ ∂A.riemannianVolume :=
      Finset.sum_congr rfl fun i _ => hi i
    _ = ∫ θ, f θ ∂A.riemannianVolume := by
      rw [← integral_iUnion_fintype A.measurableSet_image_integrationCell
        A.pairwiseDisjoint_image_integrationCell (fun _ => hf.integrableOn),
        A.iUnion_image_integrationCell, setIntegral_univ]

end

end Schauder
