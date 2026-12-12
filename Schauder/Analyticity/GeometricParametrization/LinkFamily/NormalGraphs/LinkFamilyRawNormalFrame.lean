import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyMinimalGraphAtlas

/-! # Augmented frames for normal graphs before spherical normalization -/

namespace Schauder.Analyticity

open ContinuousLinearMap Set
open scoped InnerProductSpace ContDiff

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- Multiplication of a chart by a differentiable nonvanishing scalar field
preserves the radial and tangential span and the full rank of the augmented frame. -/
theorem sphericalChartRadialDifferential_smul {c : Vec l → ℝ} {Y : Vec l → Vec d}
    {p : Vec l} (hc : DifferentiableAt ℝ c p) (hY : DifferentiableAt ℝ Y p) (hn : c p ≠ 0) :
    let X := fun q => c q • Y q
    let F := sphericalChartRadialDifferential l d (X p, fderiv ℝ X p)
    let G := sphericalChartRadialDifferential l d (Y p, fderiv ℝ Y p)
    F.range = G.range ∧ (Function.Injective F ↔ Function.Injective G) := by
  intro X F G
  let D := fderiv ℝ c p
  let φ : WithLp 2 (ℝ × Vec l) → WithLp 2 (ℝ × Vec l) := fun z =>
    WithLp.toLp 2 (z.ofLp.1 * c p + D z.ofLp.2, c p • z.ofLp.2)
  have hφinv (z : WithLp 2 (ℝ × Vec l)) :
      φ (WithLp.toLp 2 ((z.ofLp.1 - D ((c p)⁻¹ • z.ofLp.2)) / c p,
        (c p)⁻¹ • z.ofLp.2)) = z := by
    change WithLp.toLp 2 (((z.ofLp.1 - D ((c p)⁻¹ • z.ofLp.2)) / c p) * c p +
      D ((c p)⁻¹ • z.ofLp.2), c p • ((c p)⁻¹ • z.ofLp.2)) = z
    congr 1
    exact Prod.ext (by rw [div_mul_cancel₀ _ hn, sub_add_cancel])
      (by rw [smul_smul, mul_inv_cancel₀ hn, one_smul])
  have hsurj : Function.Surjective φ := fun z => ⟨_, hφinv z⟩
  have hinj : Function.Injective φ := by
    intro a b hab
    have h := congrArg WithLp.ofLp hab
    have ht : c p • a.ofLp.2 = c p • b.ofLp.2 := congrArg Prod.snd h
    have ht' : a.ofLp.2 = b.ofLp.2 := (smul_right_injective _ hn) ht
    have hr : a.ofLp.1 * c p + D a.ofLp.2 = b.ofLp.1 * c p + D b.ofLp.2 := congrArg Prod.fst h
    rw [ht', add_left_inj, mul_left_inj' hn] at hr
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Vec l)).injective (Prod.ext hr ht')
  have hF (z : WithLp 2 (ℝ × Vec l)) : F z = G (φ z) := by
    dsimp only [F, G, X, φ]
    rw [sphericalChartRadialDifferential_apply, sphericalChartRadialDifferential_apply,
      WithLp.ofLp_toLp, fderiv_fun_smul hc hY]
    simp only [add_apply, smul_apply, smulRight_apply, map_smul, smul_smul, add_smul, D]
    abel
  constructor
  · ext w
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨φ z, (hF z).symm⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨a, ha⟩ := hsurj z
      exact ⟨a, (hF a).trans (congrArg G ha)⟩
  · constructor
    · intro hG x y hxy
      obtain ⟨a, rfl⟩ := hsurj x
      obtain ⟨b, rfl⟩ := hsurj y
      exact congrArg φ (hG ((hF a).trans (hxy.trans (hF b).symm)))
    · intro hG a b hab
      exact hinj (hG ((hF a).symm.trans (hab.trans (hF b))))

/-- The actual moving spherical normal fiber is the complement of the
augmented frame formed by adding the height directly to the reference chart. -/
theorem sphericalNormalFiber_linkNormalGraphChart_eq_orthogonal_rawFrame
    (A : LinkAtlas l Γ) (v : NormalSection Γ) {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source) (h : isC2MinimalLinkGraph A v) :
    let Y := fun q => (A.param i q).val + (v (A.param i q)).val
    sphericalNormalFiber (range (linkDirection v)) (linkNormalGraphChart A v i p) =
        (sphericalChartRadialDifferential l d (Y p, fderiv ℝ Y p)).rangeᗮ ∧
      Function.Injective (sphericalChartRadialDifferential l d (Y p, fderiv ℝ Y p)) := by
  intro Y
  let X := fun q => (linkNormalGraphChart A v i q).val
  have hY : DifferentiableAt ℝ Y p := by
    apply ((A.smooth_param i 2).contDiffAt ((A.param i).open_source.mem_nhds hp)).differentiableAt
      (by decide) |>.add
    exact ((h.2.2 i).1.contDiffAt ((A.param i).open_source.mem_nhds hp)).differentiableAt (by decide)
  have hne : Y p ≠ 0 := by
    intro hz
    have hunit := Metric.mem_sphere.mp (h.2.1 (mem_range_self (A.param i p)))
    change dist (‖Y p‖⁻¹ • Y p) 0 = 1 at hunit
    simp [hz] at hunit
  have hXnorm (q : Vec l) : ‖X q‖ = 1 := by
    change ‖linkDirection v (A.param i q)‖ = 1
    simpa only [dist_zero_right] using Metric.mem_sphere.mp (h.2.1 (mem_range_self (A.param i q)))
  have hX : ContDiffAt ℝ 2 X p :=
    contDiffAt_graphChart_of_height A v h.2.1 hp 2
      ((h.2.2 i).1.contDiffAt ((A.param i).open_source.mem_nhds hp))
  have hreg : Function.Injective (fderiv ℝ X p) := ((h.2.2 i).2 p hp).1
  have horth (a : Vec l) : ⟪X p, fderiv ℝ X p a⟫_ℝ = 0 := by
    have hconst : (fun q => ‖X q‖ ^ 2) = fun _ => (1 : ℝ) := by
      funext q
      rw [hXnorm, one_pow]
    have hf : DifferentiableAt ℝ X p := hX.differentiableAt (by decide)
    have hz := congrArg (fun L : Vec l →L[ℝ] ℝ => L a) (hf.hasFDerivAt.norm_sq).fderiv
    have hzero : fderiv ℝ (fun _ : Vec l => (1 : ℝ)) p = 0 :=
      (hasFDerivAt_const (x := p) (1 : ℝ)).fderiv
    rw [hconst, hzero, zero_apply, two_nsmul, add_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply] at hz
    linarith
  have hNormalize := sphericalChartRadialDifferential_smul
    ((hY.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)) hY
    (inv_ne_zero (norm_ne_zero_iff.mpr hne))
  change (sphericalChartRadialDifferential l d (X p, fderiv ℝ X p)).range =
    (sphericalChartRadialDifferential l d (Y p, fderiv ℝ Y p)).range ∧ _ at hNormalize
  exact ⟨(sphericalNormalFiber_linkNormalGraphChart_eq_orthogonal_radialChartDerivative
    A v hp h.1 hX hreg).trans (congrArg Submodule.orthogonal hNormalize.1),
    hNormalize.2.mp (injective_sphericalChartRadialDifferential _ _ (hXnorm p) hreg horth)⟩

end
end Schauder.Analyticity
