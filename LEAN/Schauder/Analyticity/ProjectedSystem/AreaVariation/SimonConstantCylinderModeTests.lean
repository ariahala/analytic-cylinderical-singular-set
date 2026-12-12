import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonConstantCylinderFubini
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonConstantCylinderAmbientTest
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonCylinderAngularTestExtension
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonCovariantAreaUniformTaylor

/-! # The three weak physical variations on a constant cylinder -/

namespace Schauder.Analyticity

open Set MeasureTheory
open scoped ContDiff

noncomputable section

variable {d l k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- Physical area variation against the product of a scalar base test and
a transverse angular direction. -/
def simonConstantCylinderSeparableVariation {E : Type*} (v : E → NormalSection Γ)
    (hk : k = l+1) (a : Vec d) (b : E) (φ : Point n → ℝ) (W : Γ → Vec d) : ℝ :=
  let T := simonEuclideanChartCoords n hk
  let V (i : Fin A.count) (z : Vec (k+n)) : Vec (d+n) :=
    (splitCoords d n).symm (φ (T z).1 • W (A.param i (T z).2),0)
  ∑ i, ∫ z in simonChartIntegrationCell A hk (Ioi (0 : ℝ) ×ˢ (univ : Set (Vec n))) i,
    fderiv ℝ regularChartJacobian (fderiv ℝ (simonConstantCylinderChart (A := A) v hk i a b) z)
      (fderiv ℝ (V i) z)

set_option cleanup.letToHave false in
/-- The weak physical Gram variation vanishes on a translated minimal
cylinder for every compact positive-radius base test and smooth angular
direction on the original link. -/
theorem simonConstantCylinderSeparableVariation_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E → NormalSection Γ)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (hk : k = l+1) (a : Vec d) (b : E)
    (w : SmoothNormalSection A) (hw : isMinimalLinkGraph A w) (hv : v b = w.val)
    (φ : Point n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set (Vec n)))
    (W : Γ → Vec d) (hW : ∀ i, ContDiffOn ℝ ∞ (fun x => W (A.param i x)) (A.param i).source) :
    simonConstantCylinderSeparableVariation (A := A) v hk a b φ W = 0 := by
  let B := deformedLinkAtlas A w hw
  let e := hw.1.toHomeomorph
  let W' : range (linkDirection w.val) → Vec d := W ∘ e.symm
  have hW' (i : Fin B.count) : ContDiffOn ℝ ∞ (fun x => W' (B.param i x)) (B.param i).source := by
    change ContDiffOn ℝ ∞ (fun x => W (e.symm (e (A.param i x)))) (B.param i).source
    rw [show (B.param i).source = (A.param i).source from deformedLinkAtlas_source A w hw i]
    simpa only [Homeomorph.symm_apply_apply] using hW i
  obtain ⟨Y,hY,_,hRep,_⟩ := LinkAtlas.exists_smooth_ambient_extension B W' hW' isOpen_univ (subset_univ _)
  let X := constantCylinderAmbientTest a φ Y
  let T := simonEuclideanChartCoords n hk
  let V (i : Fin A.count) (z : Vec (k+n)) : Vec (d+n) :=
    (splitCoords d n).symm (φ (T z).1 • W (A.param i (T z).2),0)
  apply sum_integral_simonConstantCylinderChartVariation_eq_zero v hs hk a b w hw hv X
    ((contDiff_constantCylinderAmbientTest a hφ hY hφs).of_le (by simp))
    (hasCompactSupport_constantCylinderAmbientTest a hc Y) (fun _ => rfl) V
  intro i z hz
  have hr : 0 < (T z).1.1 := hz.1.1
  have heθ : Y (linkDirection w.val (A.param i (T z).2)) = W (A.param i (T z).2) := by
    change Y (e (A.param i (T z).2)).val = W (A.param i (T z).2)
    simpa only [W', Function.comp_apply, Homeomorph.symm_apply_apply] using hRep (e (A.param i (T z).2))
  change (splitCoords d n).symm (X ((splitCoords d n)
    (simonConstantCylinderChart (A := A) v hk i a b z))) = V i z
  simp only [simonConstantCylinderChart, simonSlicePoint_zero_constGauge,
    ContinuousLinearEquiv.apply_symm_apply, hv]
  have hunit := mem_sphere_zero_iff_norm.mp
    (hw.2.2.choose_spec.1.2.1 (mem_range_self (A.param i (T z).2)))
  change (splitCoords d n).symm
    (constantCylinderAmbientTest a φ Y (a + (T z).1.1 • linkDirection w.val (A.param i (T z).2),
      (T z).1.2)) = (splitCoords d n).symm (φ (T z).1 • W (A.param i (T z).2), 0)
  rw [constantCylinderAmbientTest_apply_on_cylinder a φ Y hr hunit (T z).1.2, heθ]

open private contDiffOn_labelPartial from Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonCovariantAreaUniformTaylor

variable {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}

set_option cleanup.letToHave false in
/-- The translation, degree-one and transported-height test velocities have
zero weak physical first variation on each constant member of the family. -/
theorem simonConstantCylinderModeVariations_eq_zero
    (chart : NormalizedLinkChart A k) {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hgeom : HasSimonGaugeModelGeometry A hs k n U v) (hk : k = l+1) (a : Vec d)
    (b : chart.domain) (hb : b.val ∈ U) (hv : v b.val = (chart.height b).val)
    (φ : Point n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set (Vec n)))
    (c : Vec d) (u : ↥(linkDegreeOneSubspace A k)) (η : SmoothNormalSection A) :
    simonConstantCylinderSeparableVariation (A := A) v hk a b.val φ (fun _ => c) = 0 ∧
    simonConstantCylinderSeparableVariation (A := A) v hk a b.val (fun p => p.1 * φ p)
      (fun θ => fderiv ℝ (fun β => linkDirection (v β) θ) b.val u) = 0 ∧
    simonConstantCylinderSeparableVariation (A := A) v hk a b.val φ
      (fun θ => linkPolarNormalTransportAt (v b.val) θ (η.val θ).val) = 0 := by
  obtain ⟨_,_,_,hg⟩ := hgeom
  let pair (x : Vec l) : ↥(linkDegreeOneSubspace A k) × Vec l := (b.val,x)
  have hPair : ContDiff ℝ ∞ pair := contDiff_const.prodMk contDiff_id
  have hMaps (i : Fin A.count) : MapsTo pair (A.param i).source (U ×ˢ (A.param i).source) :=
    fun _ hx => ⟨hb,hx⟩
  have hLabel (i : Fin A.count) : ContDiffOn ℝ ∞
      (fun x => fderiv ℝ (fun β => linkDirection (v β) (A.param i x)) b.val u) (A.param i).source := by
    let f (z : ↥(linkDegreeOneSubspace A k) × Vec l) := linkDirection (v z.1) (A.param i z.2)
    have hf : ContDiffOn ℝ ∞ f (U ×ˢ (A.param i).source) := hg.2.1 i
    have h := (contDiffOn_labelPartial (hU.prod (A.param i).open_source) hf).clm_apply
      (contDiffOn_const (c := u))
    simpa only [Function.comp_def, pair, f] using h.comp hPair.contDiffOn (hMaps i)
  have hHigh (i : Fin A.count) : ContDiffOn ℝ ∞
      (fun x => linkPolarNormalTransportAt (v b.val) (A.param i x) (η.val (A.param i x)).val)
      (A.param i).source := by
    have h := (hg.2.2.1 i).comp hPair.contDiffOn (hMaps i)
    simpa only [Function.comp_apply, pair] using h.clm_apply (contDiffOn_infty.mpr (η.property i))
  refine ⟨simonConstantCylinderSeparableVariation_eq_zero v hs hk a b.val (chart.height b)
    (chart.minimal b) hv φ hφ hc hφs _ (fun _ => contDiffOn_const), ?_,
    simonConstantCylinderSeparableVariation_eq_zero v hs hk a b.val (chart.height b)
      (chart.minimal b) hv φ hφ hc hφs _ hHigh⟩
  exact simonConstantCylinderSeparableVariation_eq_zero v hs hk a b.val (chart.height b)
    (chart.minimal b) hv _ (contDiff_fst.mul hφ) hc.mul_left
    (tsupport_mul_subset_right.trans hφs) _ hLabel

end

end Schauder.Analyticity
