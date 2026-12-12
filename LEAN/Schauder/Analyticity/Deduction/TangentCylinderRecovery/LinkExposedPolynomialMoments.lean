import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkNormalRayTube
import Schauder.Analyticity.Deduction.TangentCylinderRecovery.LinkConcentratingPolynomialWeight
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-! # Exposing a spherical link point with polynomial area moments -/

namespace Schauder.Analyticity

open Bundle Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff InnerProductSpace Manifold Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem inner_normal_radial (θ : Γ) (w : sphericalNormalFiber Γ θ) :
    ⟪θ.val, w.val⟫_ℝ = 0 :=
  Submodule.inner_right_of_mem_orthogonal
    (Submodule.subset_span (mem_insert θ.val (linkVelocities Γ θ))) w.property

private theorem inner_velocity_radial (hs : ∀ θ : Γ, ‖θ.val‖ = 1) {θ : Γ}
    {w : Vec d} (hw : w ∈ linkVelocities Γ θ) : ⟪θ.val, w⟫_ℝ = 0 := by
  obtain ⟨c, hc, hΓ, hD⟩ := hw
  have hnorm : (fun t : ℝ ↦ ‖c t‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
    funext t
    rw [show ‖c t‖ = 1 from hs ⟨c t, hΓ t⟩, one_pow]
  have hzero := hD.norm_sq.deriv
  rw [hnorm, deriv_const, hc] at hzero
  linarith only [hzero]

private theorem sub_radial_mem_sphericalNormalFiber_of_max (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (a : Vec d) {θ : Γ} (hmax : ∀ ξ : Γ, ⟪a, ξ.val⟫_ℝ ≤ ⟪a, θ.val⟫_ℝ) :
    ⟪a, θ.val⟫_ℝ • θ.val - a ∈ sphericalNormalFiber Γ θ := by
  rw [sphericalNormalFiber, Submodule.mem_orthogonal]
  intro w hw
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · intro w hw
    rcases mem_insert_iff.mp hw with rfl | hw
    · simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hs θ,
        one_pow, mul_one, sub_eq_zero]
      exact real_inner_comm _ _
    · obtain ⟨c, hc, hΓ, hD⟩ := hw
      have hloc : IsLocalMax (fun t : ℝ ↦ ⟪a, c t⟫_ℝ) 0 :=
        Eventually.of_forall fun t ↦ by
          change ⟪a, c t⟫_ℝ ≤ ⟪a, c 0⟫_ℝ
          rw [hc]
          exact hmax ⟨c t, hΓ t⟩
      have hinner : ⟪a, w⟫_ℝ = 0 := by
        have hder := ((innerSL ℝ a).hasFDerivAt (x := c 0)).comp_hasDerivAt 0 hD
        exact hder.deriv.symm.trans hloc.deriv_eq_zero
      have hrad := inner_velocity_radial hs (θ := θ) ⟨c, hc, hΓ, hD⟩
      have hrad' : ⟪w, θ.val⟫_ℝ = 0 := inner_eq_zero_symm.mp hrad
      have hinner' : ⟪w, a⟫_ℝ = 0 := inner_eq_zero_symm.mp hinner
      rw [inner_sub_right, real_inner_smul_right, hrad', hinner', mul_zero, sub_self]
  · exact inner_zero_left _
  · intro x y _ _ hx hy
    simp only [inner_add_left, hx, hy, add_zero]
  · intro c x _ hx
    simp only [real_inner_smul_left, hx, mul_zero]

/-- Adding a sufficiently small spherical normal vector to a reference point
gives a linear functional with a unique maximum at that point on the link. -/
theorem exists_link_exposing_normalRadius (A : LinkAtlas l Γ)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (θ₀ : Γ) (w : sphericalNormalFiber Γ θ₀), ‖w.val‖ < ε →
      ∀ θ : Γ, θ ≠ θ₀ → ⟪θ₀.val + w.val, θ.val⟫_ℝ < ⟪θ₀.val + w.val, θ₀.val⟫_ℝ := by
  obtain ⟨δ, hδ, hinj⟩ := exists_thickening_injOn_linkNormalRayPoint A hs
  refine ⟨δ / 2, half_pos hδ, fun θ₀ w hw ↦ ?_⟩
  let a := θ₀.val + w.val
  let z₀ : LinkNormalRayCoordinates Γ :=
    ⟨(1, θ₀, -w.val), (sphericalNormalFiber Γ θ₀).neg_mem w.property⟩
  have hz₀ : z₀ ∈ thickening δ (range (linkNormalRayCenter (Γ := Γ))) := by
    refine mem_thickening_iff.mpr ⟨linkNormalRayCenter θ₀, mem_range_self _, ?_⟩
    change max (dist (1 : ℝ) 1) (max (dist θ₀ θ₀) (dist (-w.val) 0)) < δ
    rw [max_lt_iff, max_lt_iff, dist_self, dist_self, dist_zero_right, norm_neg]
    exact ⟨hδ, hδ, hw.trans (half_lt_self hδ)⟩
  have huniq (θ : Γ) (hmax : ∀ ξ : Γ, ⟪a, ξ.val⟫_ℝ ≤ ⟪a, θ.val⟫_ℝ) : θ = θ₀ := by
    let r := ⟪a, θ.val⟫_ℝ
    have hdistSq : ‖a - θ.val‖ ^ 2 ≤ ‖a - θ₀.val‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_sub_sq_real, hs θ, hs θ₀]
      linarith only [hmax θ₀]
    have hdist : ‖a - θ.val‖ ≤ ‖w.val‖ := by
      have h := (sq_le_sq₀ (norm_nonneg (a - θ.val)) (norm_nonneg (a - θ₀.val))).mp hdistSq
      simpa only [a, add_sub_cancel_left] using h
    have hr : |r - 1| ≤ ‖a - θ.val‖ := by
      have hc : ⟪a - θ.val, θ.val⟫_ℝ = r - 1 := by
        simp only [r, inner_sub_left, real_inner_self_eq_norm_sq, hs θ, one_pow]
      simpa only [hc, hs θ, mul_one] using abs_real_inner_le_norm (a - θ.val) θ.val
    have hn : ‖r • θ.val - a‖ ≤ 2 * ‖a - θ.val‖ := by
      have heq : r • θ.val - a = (r - 1) • θ.val + (θ.val - a) := by
        rw [sub_smul, one_smul]
        abel
      rw [heq]
      apply (norm_add_le _ _).trans
      rw [norm_smul, Real.norm_eq_abs, hs θ, mul_one, norm_sub_rev]
      linarith only [hr]
    let z : LinkNormalRayCoordinates Γ :=
      ⟨(r, θ, r • θ.val - a), sub_radial_mem_sphericalNormalFiber_of_max hs a hmax⟩
    have hz : z ∈ thickening δ (range (linkNormalRayCenter (Γ := Γ))) := by
      refine mem_thickening_iff.mpr ⟨linkNormalRayCenter θ, mem_range_self _, ?_⟩
      change max (dist r 1) (max (dist θ θ) (dist (r • θ.val - a) 0)) < δ
      rw [max_lt_iff, max_lt_iff, dist_self, dist_zero_right, Real.dist_eq]
      exact ⟨(hr.trans hdist).trans_lt (hw.trans (half_lt_self hδ)), hδ,
        hn.trans_lt (by linarith only [hdist, hw])⟩
    have hp : linkNormalRayPoint z = linkNormalRayPoint z₀ := by
      change r • θ.val - (r • θ.val - a) = 1 • θ₀.val - (-w.val)
      simp only [sub_sub_cancel, one_smul, sub_neg_eq_add, a]
    exact congrArg (fun q : LinkNormalRayCoordinates Γ ↦ q.val.2.1) (hinj hz hz₀ hp)
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  have hcont : Continuous (fun θ : Γ ↦ ⟪a, θ.val⟫_ℝ) :=
    (innerSL ℝ a).continuous.comp continuous_subtype_val
  obtain ⟨ξ, -, hξ⟩ := isCompact_univ.exists_isMaxOn ⟨θ₀, mem_univ _⟩ hcont.continuousOn
  have hξ₀ := huniq ξ (fun q ↦ hξ (mem_univ q))
  subst ξ
  intro θ hθ
  apply lt_of_le_of_ne (hξ (mem_univ θ))
  intro heq
  exact hθ (huniq θ (fun q ↦ heq ▸ hξ (mem_univ q)))

private theorem exists_polynomial_fderiv_affine_pow (a : Vec d) (B : ℝ) (n : ℕ) :
    ∃ P : MvPolynomial (Fin d) ℝ, ∀ x u : Vec d,
      fderiv ℝ (fun y : Vec d ↦ MvPolynomial.eval (fun j ↦ y j) P) x u =
        ((n : ℝ) + 1) * (B + ⟪a, x⟫_ℝ) ^ n * ⟪a, u⟫_ℝ := by
  let P : MvPolynomial (Fin d) ℝ :=
    (MvPolynomial.C B + ∑ j : Fin d, MvPolynomial.C (a j) * MvPolynomial.X j) ^ (n + 1)
  have hP : (fun y : Vec d ↦ MvPolynomial.eval (fun j ↦ y j) P) =
      fun y ↦ (B + ⟪a, y⟫_ℝ) ^ (n + 1) := by
    funext y
    simp only [P, map_pow, map_add, map_sum, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, PiLp.inner_apply, Real.inner_apply, mul_comm]
  refine ⟨P, fun x u ↦ ?_⟩
  rw [hP]
  have hder := ((innerSL ℝ a).hasFDerivAt (x := x)).const_add B |>.pow (n + 1)
  change fderiv ℝ (fun y : Vec d ↦ (B + (innerSL ℝ a) y) ^ (n + 1)) x u = _
  rw [hder.fderiv]
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, smul_apply,
    nsmul_eq_mul, smul_eq_mul, innerSL_apply_apply]

/-- A finite measure positive on nonempty open sets detects every nonzero
continuous spherical normal field by the differential of a polynomial. -/
theorem exists_positive_integral_polynomialDifferential (A : LinkAtlas l Γ)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (μ : Measure Γ) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (v : NormalSection Γ) (hcont : Continuous fun θ ↦ (v θ).val) (hv : v ≠ 0) :
    ∃ P : MvPolynomial (Fin d) ℝ, 0 < ∫ θ,
      fderiv ℝ (fun x : Vec d ↦ MvPolynomial.eval (fun j ↦ x j) P) θ.val (v θ).val ∂μ := by
  obtain ⟨ε, hε, hexpose⟩ := exists_link_exposing_normalRadius A hs
  have hnonzero : ∃ θ : Γ, (v θ).val ≠ 0 := by
    by_contra! hn
    exact hv (funext fun θ ↦ Subtype.ext (hn θ))
  obtain ⟨θ₀, hθ₀⟩ := hnonzero
  let t := ε / (1 + ‖(v θ₀).val‖)
  have ht : 0 < t := div_pos hε (by positivity)
  let w : sphericalNormalFiber Γ θ₀ := t • v θ₀
  have hw : ‖w.val‖ < ε := by
    change ‖t • (v θ₀).val‖ < ε
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    unfold t
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ (by positivity)).2 (by nlinarith only [hε])
  let a := θ₀.val + w.val
  let B := ‖a‖ + 1
  let f (θ : Γ) := B + ⟪a, θ.val⟫_ℝ
  let g (θ : Γ) := ⟪a, (v θ).val⟫_ℝ
  have hf : Continuous f := continuous_const.add ((innerSL ℝ a).continuous.comp continuous_subtype_val)
  have hg : Continuous g := (innerSL ℝ a).continuous.comp hcont
  have hfpos (θ : Γ) : 0 < f θ := by
    have h := neg_le_of_abs_le (abs_real_inner_le_norm a θ.val)
    rw [hs θ, mul_one] at h
    dsimp only [f, B]
    linarith only [h]
  have hfmax (θ : Γ) (hθ : θ ≠ θ₀) : f θ < f θ₀ :=
    add_lt_add_right (hexpose θ₀ w hw θ hθ) B
  have hgpos : 0 < g θ₀ := by
    change 0 < ⟪θ₀.val + t • (v θ₀).val, (v θ₀).val⟫_ℝ
    rw [inner_add_left, inner_normal_radial θ₀ (v θ₀), zero_add, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    exact mul_pos ht (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hθ₀))
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  obtain ⟨n, hn⟩ := exists_integral_mul_pow_pos_of_unique_max μ f g θ₀ hf hg hfpos hfmax hgpos
  obtain ⟨P, hP⟩ := exists_polynomial_fderiv_affine_pow a B n
  refine ⟨P, ?_⟩
  simp_rw [hP, mul_assoc, integral_const_mul]
  exact mul_pos (by positivity) hn

open private LinkAtlas.isFiniteMeasure_riemannianVolume from
  Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

/-- The intrinsic area moment differentials on a spherical link detect every
nonzero smooth spherical normal field. -/
theorem exists_positive_riemannianVolume_integral_polynomialDifferential (A : LinkAtlas l Γ)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (v : SmoothNormalSection A) (hv : v.val ≠ 0) :
    ∃ P : MvPolynomial (Fin d) ℝ, 0 < ∫ θ,
      fderiv ℝ (fun x : Vec d ↦ MvPolynomial.eval (fun j ↦ x j) P) θ.val (v.val θ).val
        ∂A.riemannianVolume := by
  let _ := A.chartedSpace
  let _ := A.isManifold
  let _ : IsFiniteMeasure A.riemannianVolume := LinkAtlas.isFiniteMeasure_riemannianVolume A
  let _ : RiemannianBundle (fun θ : Γ ↦ TangentSpace (𝓘(ℝ, Vec l)) θ) :=
    ⟨A.inducedMetric.toRiemannianMetric⟩
  let _ := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, Vec l)) (n := ∞) (F := Vec l) (V := fun θ : Γ ↦ TangentSpace (𝓘(ℝ, Vec l)) θ)
  let _ : A.riemannianVolume.IsOpenPosMeasure := by
    change Measure.IsOpenPosMeasure (TauCeti.riemannianVolume (𝓘(ℝ, Vec l)) Γ)
    infer_instance
  exact exists_positive_integral_polynomialDifferential A hs A.riemannianVolume v.val
    (SmoothNormalSection.contMDiff_ambient A v).continuous hv

end

end Schauder.Analyticity
