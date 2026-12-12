import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderGeometricCurvature
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyHolderChartReference

/-! # Quasilinear structure of the spherical curvature in Hölder chart jets -/

namespace Schauder.Analyticity

open Filter Set TauCeti ContinuousLinearMap TopologicalSpace
open scoped NNReal Topology InnerProductSpace

noncomputable section

/-- The compact-core height and its coordinate first derivatives. -/
abbrev HolderChartLowJet (α : ℝ≥0) (X : Type*) [MetricSpace X] (l d : ℕ) :=
  HolderSpace α X (Vec d) × (Fin l → HolderSpace α X (Vec d))

/-- The compact-core coordinate Hessians of the height. -/
abbrev HolderChartHighJet (α : ℝ≥0) (X : Type*) [MetricSpace X] (l d : ℕ) :=
  Fin l → Fin l → HolderSpace α X (Vec d)

variable {X : Type*} [MetricSpace X] {α : ℝ≥0} {l d : ℕ}
variable (P₀ : HolderSpace α X (Vec d →L[ℝ] Vec d)) (x₀ : HolderSpace α X (Vec d))
  (G₀ : Fin l → HolderSpace α X (Vec d)) (H₀ : HolderChartHighJet α X l d)

/-- The chart curvature as a function of the two groups of independent height jets. -/
def holderChartJetCurvature (z : HolderChartLowJet α X l d) (w : HolderChartHighJet α X l d) :
    HolderSpace α X (Vec d) :=
  projectedChartMeanCurvatureOfHolderHeightJet P₀ x₀ z.1 (G₀ + z.2) (H₀ + w)

private theorem secondJet_add_smul (c : ℝ) (Y Ga Gb H W : Vec d) (t : ℝ) :
    sphericalNormalizationSecondChartJet c Y Ga Gb (H + t • W) =
      sphericalNormalizationSecondChartJet c Y Ga Gb H +
        t • sphericalNormalizationFirstChartJet c Y W := by
  simp only [sphericalNormalizationSecondChartJet, sphericalNormalizationFirstChartJet,
    inner_add_right, real_inner_smul_right, smul_add, smul_sub, smul_smul]
  module

private theorem curvature_add_smul_highJet (z : HolderChartLowJet α X l d)
    (w : HolderChartHighJet α X l d) :
    ∃ k : HolderSpace α X (Vec d), ∀ t : ℝ,
      holderChartJetCurvature P₀ x₀ G₀ H₀ z (t • w) =
        holderChartJetCurvature P₀ x₀ G₀ H₀ z 0 + t • k := by
  let c := holderNormalGraphScale z.1
  let Y := x₀ + z.1
  let G := G₀ + z.2
  let T (a : Fin l) := holderSphericalNormalizationFirstChartJet c Y (G a)
  let g := (holderChartGram T)⁻¹
  let Q := holderChartNormalProjection (Fin.cons (holderNormalGraphPosition x₀ z.1) T)
  let D (a b : Fin l) := holderSphericalNormalizationFirstChartJet c Y (w a b)
  let K (h : HolderChartHighJet α X l d) (a b : Fin l) :=
    holderSphericalNormalizationSecondChartJet c Y (G a) (G b) ((H₀ + h) a b)
  refine ⟨projectedChartMeanCurvatureOfHolderCoefficients P₀ (fun a b => g a b) Q D, ?_⟩
  intro t
  apply HolderSpace.ext
  intro x
  have hK (a b : Fin l) : K (t • w) a b x = K 0 a b x + t • D a b x := by
    simp only [K, D, holderSphericalNormalizationSecondChartJet_apply,
      holderSphericalNormalizationFirstChartJet_apply, add_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      HolderSpace.add_apply, HolderSpace.smul_apply, secondJet_add_smul]
  change projectedChartMeanCurvatureOfHolderCoefficients P₀ (fun a b => g a b) Q (K (t • w)) x = _
  change _ = (projectedChartMeanCurvatureOfHolderCoefficients P₀ (fun a b => g a b) Q (K 0) +
    t • projectedChartMeanCurvatureOfHolderCoefficients P₀ (fun a b => g a b) Q D) x
  have hs (a b : Fin l) (u : Vec d) : g a b x • t • u = t • g a b x • u := smul_comm _ _ _
  simp only [HolderSpace.add_apply, HolderSpace.smul_apply,
    projectedChartMeanCurvatureOfHolderCoefficients_apply, hK, map_add, map_smul, smul_add,
    hs, Finset.sum_add_distrib, ← Finset.smul_sum]

/-- On a compact core with regular reference frames the curvature is affine in
the entire Hessian field. Both coefficients depend analytically on the lower
jets at zero, and the identity holds for arbitrary Hessian norm. -/
theorem exists_analytic_affine_holderChartJetCurvature
    [CompactSpace X] [Nonempty X] (hα : 0 < α)
    (hT : ∀ x : X, (Matrix.gram ℝ (fun a : Fin l =>
      holderSphericalNormalizationFirstChartJet 1 x₀ (G₀ a) x)).det ≠ 0)
    (hAug : ∀ x : X, (Matrix.gram ℝ (Fin.cons (x₀ x) (fun a : Fin l =>
      holderSphericalNormalizationFirstChartJet 1 x₀ (G₀ a) x))).det ≠ 0) :
    ∃ (U : HolderChartLowJet α X l d → HolderSpace α X (Vec d))
      (B : HolderChartLowJet α X l d → HolderChartHighJet α X l d →L[ℝ] HolderSpace α X (Vec d)),
      AnalyticAt ℝ U 0 ∧ AnalyticAt ℝ B 0 ∧ ∀ᶠ z in 𝓝 0, ∀ w,
        holderChartJetCurvature P₀ x₀ G₀ H₀ z w = U z + B z w := by
  let Z := HolderChartLowJet α X l d
  let W := HolderChartHighJet α X l d
  let H := HolderSpace α X (Vec d)
  let F (p : Z × W) := holderChartJetCurvature P₀ x₀ G₀ H₀ p.1 p.2
  let e : Z →L[ℝ] Z × W := inl ℝ Z W
  let j : W →L[ℝ] Z × W := inr ℝ Z W
  let C := (compL ℝ W (Z × W) H).flip j
  have hF : AnalyticAt ℝ F 0 := by
    apply analyticAt_projectedChartMeanCurvatureOfHolderHeightJet hα P₀ x₀
      (v := fun p : Z × W => p.1.1) (G := fun p : Z × W => G₀ + p.1.2)
      (H := fun p : Z × W => H₀ + p.2)
    · exact analyticAt_fst.comp analyticAt_fst
    · rfl
    · intro a
      let L : Z × W →L[ℝ] H := (proj a).comp ((snd ℝ H _).comp (fst ℝ Z W))
      exact analyticAt_const.add (L.analyticAt 0)
    · intro a b
      let L : Z × W →L[ℝ] H := (proj b).comp ((proj a).comp (snd ℝ Z W))
      exact analyticAt_const.add (L.analyticAt 0)
    · simpa only [Prod.fst_zero, Prod.snd_zero, add_zero] using hT
    · simpa only [Prod.fst_zero, Prod.snd_zero, add_zero] using hAug
  have he : AnalyticAt ℝ e 0 := e.analyticAt _
  refine ⟨F ∘ e, fun z => C (fderiv ℝ F (e z)), hF.comp_of_eq he (map_zero e), ?_, ?_⟩
  · exact (C.analyticAt _).comp (hF.fderiv.comp_of_eq he (map_zero e))
  have ht : Tendsto e (𝓝 0) (𝓝 0) := (map_zero e) ▸ e.continuous.continuousAt.tendsto
  filter_upwards [ht.eventually hF.eventually_analyticAt] with z hz
  intro w
  obtain ⟨k, hk⟩ := curvature_add_smul_highJet P₀ x₀ G₀ H₀ z w
  have hline : HasDerivAt (fun t : ℝ => (z, t • w)) (j w) 0 := by
    simpa only [id_eq, one_smul] using!
      (hasDerivAt_const (0 : ℝ) z).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const w)
  have hD := hz.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline
    (show e z = (z, (0 : ℝ) • w) by simp [e])
  have hAff : HasDerivAt (fun t : ℝ => F (z, t • w)) k 0 := by
    have ha := ((hasDerivAt_id (0 : ℝ)).smul_const k).const_add (F (e z))
    simpa only [id_eq, one_smul] using!
      ha.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => hk t))
  have hSlope := hD.unique hAff
  have h1 := hk 1
  simp only [one_smul] at h1
  exact h1.trans (congrArg (F (e z) + ·) hSlope.symm)

variable {Ω : Opens (Vec l)}

/-- Restrict the value and all first coordinate derivatives of a chart height to a core. -/
def holderChartLowJetL (hconv : Convex ℝ (Ω : Set (Vec l))) (hα : α ≤ 1)
    (ι : X → Ω) (hι : LipschitzWith 1 ι) :
    CkHolderSpaceOn 2 α Ω (Vec d) →L[ℝ] HolderChartLowJet α X l d :=
  let R := HolderSpace.compLipschitzL (α := α) (Y := Vec d) ι hι
  (R.comp (holderHeightChartValueL hconv hα)).prod
    (ContinuousLinearMap.pi fun a => R.comp (holderHeightChartPartialL hconv hα a))

/-- Restrict the coordinate Hessian of a chart height to a core. -/
def holderChartHighJetL (ι : X → Ω) (hι : LipschitzWith 1 ι) :
    CkHolderSpaceOn 2 α Ω (Vec d) →L[ℝ] HolderChartHighJet α X l d :=
  let R := HolderSpace.compLipschitzL (α := α) (Y := Vec d) ι hι
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.pi fun b => R.comp (holderHeightChartHessianL a b)

/-- The spherical chart determines analytic Hölder coefficients of the compact-core
quasilinear curvature formula. Only the low jets of the represented graph must
lie in the coefficient neighborhood. -/
theorem exists_analytic_affine_geometricCurvature_on_compact_subchart
    {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (i : Fin A.count) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hΩ : Convex ℝ (Ω : Set (Vec l))) {K : Set (Vec l)} (hK : IsCompact K)
    (hne : K.Nonempty) (hconv : Convex ℝ K) (hsub : K ⊆ Ω)
    (hsource : K ⊆ (A.param i).source) (hα : α ≤ 1) (hα₀ : 0 < α) :
    let ι : K → Ω := fun p => ⟨p.val, hsub p.property⟩
    let hι : LipschitzWith 1 ι := (show Isometry ι from fun _ _ => rfl).lipschitzWith
    ∃ (U : HolderChartLowJet α K l d → HolderSpace α K (Vec d))
      (B : HolderChartLowJet α K l d → HolderChartHighJet α K l d →L[ℝ] HolderSpace α K (Vec d)),
      AnalyticAt ℝ U 0 ∧ AnalyticAt ℝ B 0 ∧ ∀ᶠ z in 𝓝 0, ∀ V : CkHolderSpaceOn 2 α Ω (Vec d),
        holderChartLowJetL hΩ hα ι hι V = z → ∀ v : NormalSection Γ,
        (∀ q : Ω, (v (A.param i q)).val = V q) → Topology.IsEmbedding (linkDirection v) →
        (∀ p : K, Function.Injective (fderiv ℝ (fun q => (linkNormalGraphChart A v i q).val) p)) →
        ∀ p : K, (U z + B z (holderChartHighJetL ι hι V)) p =
          (projectedLinkMeanCurvatureInChart A v i p).val := by
  intro ι hι
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : Nonempty K := hne.to_subtype
  obtain ⟨P₀, x₀, G₀, H₀, hP, hx, hG, hH⟩ :=
    exists_holderReferenceChartFields A i hsphere hK hconv hsource hα
  have hT (p : K) (a : Fin l) :
      holderSphericalNormalizationFirstChartJet 1 x₀ (G₀ a) p = linkChartVector (A.param i) a p := by
    rw [holderSphericalNormalizationFirstChartJet_apply, hx, hG]
    have ho : ⟪(A.param i p).val, linkChartVector (A.param i) a p⟫_ℝ = 0 :=
      A.inner_chartDerivative_radial_eq_zero hsphere (hsource p.property) (EuclideanSpace.single a 1)
    change sphericalNormalizationFirstChartJet 1 _ _ = _
    rw [sphericalNormalizationFirstChartJet, one_smul, one_pow, one_mul]
    rw [ho, zero_smul, sub_zero]
  have hframe (p : K) : LinearIndependent ℝ
      (Fin.cons ((A.param i p).val) (fun a => linkChartVector (A.param i) a p) :
        Fin (l + 1) → Vec d) :=
    linearIndependent_sphericalChartFrame (f := fun q : Vec l => (A.param i q).val) (p := p.val)
      (fun q => hsphere (A.param i q))
      (((A.smooth_param i 1).contDiffAt ((A.param i).open_source.mem_nhds
        (hsource p.property))).differentiableAt one_ne_zero)
      (A.regular_param i p (hsource p.property))
  obtain ⟨U, B, hU, hB, hAff⟩ := exists_analytic_affine_holderChartJetCurvature
    P₀ x₀ G₀ H₀ hα₀ (fun p => by simpa only [hT] using
      Matrix.det_gram_ne_zero_iff_linearIndependent.mpr (linearIndependent_finCons.mp (hframe p)).1)
    (fun p => by simpa only [hT, hx] using Matrix.det_gram_ne_zero_iff_linearIndependent.mpr (hframe p))
  have hGeom := eventually_valueJet_projectedChartMeanCurvatureOfCkHolderHeight_eq
    A i hsphere hΩ hα hα₀ ι hι (fun p => hsource p.property) P₀ x₀ G₀ H₀ hP hx hG hH
  let π₀ := fst ℝ (HolderSpace α K (Vec d)) (Fin l → HolderSpace α K (Vec d))
  have ht : Tendsto π₀ (𝓝 0) (𝓝 0) := π₀.continuous.tendsto' 0 0 (map_zero π₀)
  refine ⟨U, B, hU, hB, ?_⟩
  filter_upwards [hAff, ht.eventually hGeom] with z hz hGeomZ
  rintro V rfl v hv hEmb hReg p
  rw [← hz]
  exact hGeomZ V rfl v hv hEmb hReg p

end

end Schauder.Analyticity
