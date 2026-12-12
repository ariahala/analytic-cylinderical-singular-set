import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonAlignedAnnulusMass

/-! # Regularity of the enlarged tilted model core -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

noncomputable section

variable {d n l k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {chart : NormalizedLinkChart A k} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}

private def cylinderProductHomeomorph (y : Vec n) :
    ↑(deformedCone (chart.height (b y)).val) × Vec n ≃ₜ cylinderAt chart Φ b y := by
  let L := fderiv ℝ Φ y
  let S := deformedCone (chart.height (b y)).val
  let K := cylinderAt chart Φ b y
  let G := simonAlignedToAmbient L
  let F := simonAmbientToAligned L
  have hGF (x : Vec (d + n)) : G (F x) = x := by
    change (splitCoords d n).symm (spineRotation L (inverseSpineRotation L ((splitCoords d n) x))) = x
    rw [spineRotation_inverseSpineRotation, ContinuousLinearEquiv.symm_apply_apply]
  have hFG (z : Vec d × Vec n) : F (G z) = z := by
    change inverseSpineRotation L ((splitCoords d n) ((splitCoords d n).symm (spineRotation L z))) = z
    rw [ContinuousLinearEquiv.apply_symm_apply, inverseSpineRotation_spineRotation]
  have hG (x : S × Vec n) : G (x.1.val, x.2) ∈ K := by
    change splitCoords d n ((splitCoords d n).symm (spineRotation L (x.1.val, x.2))) ∈ centeredCylinder L _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨_, ⟨x.1.property, mem_univ _⟩, rfl⟩
  have hF (x : K) : (F x.val).1 ∈ S := by
    obtain ⟨q, hq, hEq⟩ := x.property
    change (inverseSpineRotation L ((splitCoords d n) x.val)).1 ∈ S
    rw [← hEq, inverseSpineRotation_spineRotation]
    exact hq.1
  have hGc : Continuous G := by
    change Continuous (fun z => (splitCoords d n).symm (spineRotation L z))
    simpa only [Function.comp_def, spineRotationCLM_apply] using
      (splitCoords d n).symm.continuous.comp (spineRotationCLM L).continuous
  have hFc : Continuous F := by
    change Continuous (fun x => inverseSpineRotation L ((splitCoords d n) x))
    simpa only [Function.comp_def, inverseSpineRotationCLM_apply] using
      (inverseSpineRotationCLM L).continuous.comp (splitCoords d n).continuous
  let T (x : K) := F x.val
  have hTc : Continuous T := hFc.comp continuous_subtype_val
  exact {
    toFun := fun x => ⟨G (x.1.val, x.2), hG x⟩
    invFun := fun x => (⟨(F x.val).1, hF x⟩, (F x.val).2)
    left_inv := fun x => by
      apply Prod.ext
      · apply Subtype.ext
        change (F (G (x.1.val, x.2))).1 = x.1.val
        rw [hFG]
      · change (F (G (x.1.val, x.2))).2 = x.2
        rw [hFG]
    right_inv := fun x => Subtype.ext (hGF x.val)
    continuous_toFun := (hGc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
    continuous_invFun := (hTc.fst.subtype_mk _).prodMk hTc.snd }

private theorem mem_regularSet_cylinderAt_of_transverse_regular (y : Vec n)
    (x : deformedCone (chart.height (b y)).val) (z : Vec n)
    (hx : is_smooth_embedded_point k x) :
    simonAlignedToAmbient (fderiv ℝ Φ y) (x.val, z) ∈ regularSet (k + n) (cylinderAt chart Φ b y) := by
  let L := fderiv ℝ Φ y
  let T := cylinderProductHomeomorph (chart := chart) (Φ := Φ) (b := b) y
  let E := splitCoords k n
  obtain ⟨e, he, hSmooth, hRank⟩ := hx
  let e' := (E.toHomeomorph.toOpenPartialHomeomorph.trans (e.prod (OpenPartialHomeomorph.refl (Vec n)))).transHomeomorph T
  have hSource : e'.source = E ⁻¹' (e.source ×ˢ (univ : Set (Vec n))) := by
    dsimp only [e']
    rw [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.trans_source,
      Homeomorph.toOpenPartialHomeomorph_source, univ_inter, OpenPartialHomeomorph.prod_source,
      OpenPartialHomeomorph.refl_source]
    rfl
  have hTarget : T (x, z) ∈ e'.target := by
    dsimp only [e']
    rw [OpenPartialHomeomorph.transHomeomorph_target, OpenPartialHomeomorph.trans_target,
      Homeomorph.toOpenPartialHomeomorph_target, preimage_univ, inter_univ, mem_preimage,
      T.symm_apply_apply, OpenPartialHomeomorph.prod_target, OpenPartialHomeomorph.refl_target]
    exact ⟨he, mem_univ _⟩
  let G := (splitCoords d n).symm.toContinuousLinearMap.comp (spineRotationCLM L)
  let P := (ContinuousLinearMap.fst ℝ (Vec k) (Vec n)).comp E.toContinuousLinearMap
  let Q := (ContinuousLinearMap.snd ℝ (Vec k) (Vec n)).comp E.toContinuousLinearMap
  let f (u : Vec k) := (e u).val
  have hFormula : (fun a => (e' a).val) = fun a => G (f (P a), Q a) := by
    funext a
    change simonAlignedToAmbient L (f (P a), Q a) = G (f (P a), Q a)
    simp only [simonAlignedToAmbient, G, ContinuousLinearMap.comp_apply, spineRotationCLM_apply,
      ContinuousLinearEquiv.coe_coe]
  refine ⟨(T (x, z)).property, e', hTarget, ?_, ?_⟩
  · intro j
    rw [hFormula]
    have hP : MapsTo P e'.source e.source := by
      intro a ha
      rw [hSource] at ha
      exact ha.1
    exact G.contDiff.comp_contDiffOn (((hSmooth j).comp P.contDiff.contDiffOn hP).prodMk Q.contDiff.contDiffOn)
  · intro a ha
    rw [hFormula]
    have ha' : P a ∈ e.source := by rw [hSource] at ha; exact ha.1
    have hfd : DifferentiableAt ℝ f (P a) :=
      ((hSmooth 1).contDiffAt (e.open_source.mem_nhds ha')).differentiableAt (by simp)
    have hPair := (hfd.hasFDerivAt.comp a P.hasFDerivAt).prodMk Q.hasFDerivAt
    have hDer : HasFDerivAt (fun u => G (f (P u), Q u))
        (G.comp (((fderiv ℝ f (P a)).comp P).prod Q)) a := G.hasFDerivAt.comp a hPair
    rw [hDer.fderiv]
    have hG : Function.Injective G := by
      intro u v huv
      change (splitCoords d n).symm (spineRotationCLM L u) =
        (splitCoords d n).symm (spineRotationCLM L v) at huv
      have h := congrArg (inverseSpineRotation L) ((splitCoords d n).symm.injective huv)
      simpa only [spineRotationCLM_apply, inverseSpineRotation_spineRotation] using h
    intro u v huv
    have hPairEq := hG huv
    have hP : P u = P v := hRank (P a) ha' (congrArg (fun q : Vec d × Vec n => q.1) hPairEq)
    have hQ : Q u = Q v := congrArg (fun q : Vec d × Vec n => q.2) hPairEq
    exact E.injective (Prod.ext hP hQ)

/-- The enlarged annulus is regular in the tilted comparison cylinder: its
transverse radius is positive, so each radial chart from `chart.minimal`
extends through the axial product and the exact alignment. -/
theorem simonComparisonAnnularCore_subset_regularSet_cylinderAt
    (hk : k = l + 1) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (y : Vec n) :
    simonComparisonAnnularCore (fderiv ℝ Φ y) (chart.height (b y)).val ⊆
      regularSet (k + n) (cylinderAt chart Φ b y) := by
  rintro _ ⟨q, hq, rfl⟩
  let v := (chart.height (b y)).val
  let w := q.1 • linkDirection v q.2.1
  have hRadial : 0 < q.1 := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hq.1
  have hθ : ‖linkDirection v q.2.1‖ = 1 := by
    simpa only [mem_sphere, dist_zero_right] using linkDirection_mem_sphere v q.2.1 (hsphere q.2.1)
  have hNorm : ‖w‖ = q.1 := by
    change ‖q.1 • linkDirection v q.2.1‖ = q.1
    rw [norm_smul, Real.norm_of_nonneg hRadial.le, hθ, mul_one]
  have hne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hNorm]; exact hRadial.ne')
  have hw : w ∈ deformedCone v :=
    Or.inr ⟨q.1, ⟨linkDirection v q.2.1, mem_range_self q.2.1⟩, hRadial, rfl⟩
  let w' : deformedCone v := ⟨w, hw⟩
  obtain ⟨B, hB⟩ := (chart.minimal (b y)).2.2
  have hReg : is_smooth_embedded_point k w' := by
    rw [hk]
    exact hB.2.2.1 w' hne
  exact mem_regularSet_cylinderAt_of_transverse_regular (chart := chart) (Φ := Φ) (b := b) y w' q.2.2 hReg

end

end Schauder.Analyticity
