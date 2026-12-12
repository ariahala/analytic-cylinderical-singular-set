import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkChartChordLipschitz
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonAngularLinkOpenImage
import Schauder.Analyticity.Deduction.TangentCylinderRecovery.SimonFrozenProfileAngularReconstruction
import Schauder.Analyticity.Deduction.TangentCylinderRecovery.SimonHorizontalStraighteningEmbedding
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonSliceEmbeddingAngular
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Angular embedding and coverage from a small frozen ray perturbation -/

namespace Schauder.Analyticity

open Set Filter Metric
open scoped ContDiff ENNReal InnerProductSpace Topology

open private contDiffAt_normalize from Schauder.Analyticity.GeometricParametrization.SimonInput.SimonWitnessLinkChartSmall

variable {d l k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

private theorem norm_fderiv_apply_le_of_chord_bound {F G : Vec l → Vec d} {p u : Vec l} {a : ℝ}
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p)
    (hchord : ∀ z, ‖F z - F p‖ ≤ a * ‖G z - G p‖) :
    ‖fderiv ℝ F p u‖ ≤ a * ‖fderiv ℝ G p u‖ := by
  let g (t : ℝ) := p + t • u
  have hg : HasDerivAt g u 0 := by
    simpa only [g, id_eq, one_smul] using
      (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add p)
  have hgp : g 0 = p := by simp [g]
  have h₁ := (hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hg hgp.symm).tendsto_slope.norm
  have h₂ := ((hG.hasFDerivAt.comp_hasDerivAt_of_eq 0 hg hgp.symm).tendsto_slope.norm).const_mul a
  apply le_of_tendsto_of_tendsto' h₁ h₂
  intro t
  simp only [slope_def_module, sub_zero, Function.comp_apply, hgp, norm_smul]
  calc
    ‖t⁻¹‖ * ‖F (g t) - F p‖ ≤ ‖t⁻¹‖ * (a * ‖G (g t) - G p‖) :=
      mul_le_mul_of_nonneg_left (hchord _) (norm_nonneg _)
    _ = a * (‖t⁻¹‖ * ‖G (g t) - G p‖) := by ring

/-- A smooth angular position whose correction has chord Lipschitz constant
strictly below one is a regular embedding. The derivative estimate follows by
applying the same chord bound along each chart parameter line. -/
theorem regularAngularLinkEmbedding_of_chord_bound (A : LinkAtlas l Γ) (F : Γ → Vec d)
    (hs : ∀ i m, ContDiffOn ℝ (m : ℕ) (fun u => F (A.param i u)) (A.param i).source)
    {a : ℝ} (ha : a < 1)
    (hchord : ∀ ξ ζ, dist (F ξ - ξ.val) (F ζ - ζ.val) ≤ a * dist ξ ζ) :
    RegularAngularLinkEmbedding A F := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  have hc : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro ξ
    obtain ⟨i,hi⟩ := A.covers ξ
    let e := A.param i
    let p := e.symm ξ
    have hp : p ∈ e.source := e.map_target hi
    have he : e p = ξ := e.right_inv hi
    have ht := ((hs i 1).contDiffAt (e.open_source.mem_nhds hp)).continuousAt
    change Tendsto F (𝓝 ξ) (𝓝 (F ξ))
    rw [← he, ← e.map_nhds_eq hp, tendsto_map'_iff]
    exact ht
  have hi : Function.Injective F := by
    intro ξ ζ hEq
    by_contra hne
    have hpos := dist_pos.mpr hne
    have h := hchord ξ ζ
    change ‖(F ξ - ξ.val) - (F ζ - ζ.val)‖ ≤ a * dist ξ ζ at h
    have he : (F ξ - ξ.val) - (F ζ - ζ.val) = -(ξ.val - ζ.val) := by rw [hEq]; abel
    rw [he,norm_neg,← dist_eq_norm] at h
    exact (not_le_of_gt (mul_lt_of_lt_one_left hpos ha)) h
  refine ⟨(hc.isClosedEmbedding hi).isEmbedding,hs,?_⟩
  intro i p hp
  let e := A.param i
  let f (z : Vec l) := F (e z)
  let g (z : Vec l) := (e z).val
  let h (z : Vec l) := f z - g z
  have hf : DifferentiableAt ℝ f p := ((hs i 1).contDiffAt (e.open_source.mem_nhds hp)).differentiableAt one_ne_zero
  have hg : DifferentiableAt ℝ g p := ((A.smooth_param i 1).contDiffAt
    (e.open_source.mem_nhds hp)).differentiableAt one_ne_zero
  have hh : DifferentiableAt ℝ h p := hf.sub hg
  have hd : fderiv ℝ h p = fderiv ℝ f p - fderiv ℝ g p :=
    (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  change Function.Injective (fderiv ℝ f p)
  intro x y heq
  have hz : fderiv ℝ f p (x-y) = 0 := by rw [map_sub,heq,sub_self]
  have hb := norm_fderiv_apply_le_of_chord_bound (u := x-y) hh hg (fun z => hchord (e z) (e p))
  rw [hd, sub_apply, hz, zero_sub, norm_neg] at hb
  have hv : fderiv ℝ g p (x-y) = 0 := by
    by_contra hne
    exact (not_le_of_gt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hne) ha)) hb
  rw [map_sub] at hv
  exact A.regular_param i p hp (sub_eq_zero.mp hv)

/-- Uniform angular position and chart first-derivative bounds make a smooth
position a regular embedding when the induced chord coefficient is below one. -/
theorem regularAngularLinkEmbedding_of_chart_error (C : AnnularChartCover A)
    (F : Γ → Vec d) (hs : ∀ i m, ContDiffOn ℝ (m : ℕ) (fun u => F (A.param i u)) (A.param i).source)
    {B : ℝ} (hB : 0 ≤ B) (hsmall : C.chordLipschitzConstant*B < 1)
    (hvalue : ∀ ξ, ‖F ξ - ξ.val‖ ≤ B)
    (hslope : ∀ j p, p ∈ ball (C.center j) (C.radius j) →
      ‖fderiv ℝ (fun u => F (A.param (C.index j) u) - (A.param (C.index j) u).val) p‖ ≤ B) :
    RegularAngularLinkEmbedding A F := by
  apply regularAngularLinkEmbedding_of_chord_bound A F hs hsmall
  apply C.dist_le_chordLipschitzConstant_mul (fun ξ => F ξ - ξ.val) hB hvalue ?_ hslope
  intro j
  have hsub : ball (C.center j) (C.radius j) ⊆ (A.param (C.index j)).source :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall
      (by linarith only [(C.good j).1]))).trans (C.good j).2
  exact (((hs (C.index j) 1).sub (A.smooth_param (C.index j) 1)).differentiableOn one_ne_zero).mono hsub

private theorem normalize_error_chord_bound (hsphere : ∀ ξ : Γ, ‖ξ.val‖ = 1)
    (Ξ : Γ → Vec d) {δ : ℝ} (hδ : δ ≤ 1/2)
    (hvalue : ∀ ξ, ‖Ξ ξ - ξ.val‖ ≤ δ)
    (hchord : ∀ ξ ζ, dist (Ξ ξ - ξ.val) (Ξ ζ - ζ.val) ≤ δ * dist ξ ζ)
    (ξ ζ : Γ) :
    dist (NormedSpace.normalize (Ξ ξ) - ξ.val) (NormedSpace.normalize (Ξ ζ) - ζ.val) ≤
      (34*δ)*dist ξ ζ := by
  let E (a : Γ) := Ξ a - a.val
  let r (a : Γ) := ‖Ξ a‖
  let D := dist ξ ζ
  have hD : 0 ≤ D := dist_nonneg
  have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans (hvalue ξ)
  have hE (a : Γ) : ‖E a‖ ≤ δ := hvalue a
  have hinc : ‖E ξ - E ζ‖ ≤ δ*D := by
    rw [← dist_eq_norm]
    exact hchord ξ ζ
  have hdist : ‖ξ.val - ζ.val‖ = D := (dist_eq_norm ξ.val ζ.val).symm
  have hb (a : Γ) : |r a - 1| ≤ δ := by
    simpa only [r, hsphere a] using (abs_norm_sub_norm_le (Ξ a) a.val).trans (hvalue a)
  have hlo (a : Γ) : 1/2 ≤ r a := by linarith only [(abs_le.mp (hb a)).1,hδ]
  have hhi (a : Γ) : r a ≤ 3/2 := by linarith only [(abs_le.mp (hb a)).2,hδ]
  have hpos (a : Γ) : 0 < r a := (by norm_num : (0 : ℝ) < 1/2).trans_le (hlo a)
  have hu (a : Γ) : Ξ a = a.val + E a := by dsimp only [E]; abel
  have hInner : |⟪ξ.val,E ξ⟫_ℝ - ⟪ζ.val,E ζ⟫_ℝ| ≤ (2*δ)*D := by
    have he : ⟪ξ.val,E ξ⟫_ℝ - ⟪ζ.val,E ζ⟫_ℝ =
        ⟪ξ.val-ζ.val,E ξ⟫_ℝ + ⟪ζ.val,E ξ-E ζ⟫_ℝ := by
      generalize E ξ = x
      generalize E ζ = y
      rw [inner_sub_left,inner_sub_right]
      ring
    rw [he]
    calc
      _ ≤ |⟪ξ.val-ζ.val,E ξ⟫_ℝ| + |⟪ζ.val,E ξ-E ζ⟫_ℝ| := abs_add_le ..
      _ ≤ ‖ξ.val-ζ.val‖ * ‖E ξ‖ + ‖ζ.val‖ * ‖E ξ-E ζ‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ D*δ + 1*(δ*D) := by
        rw [hdist,hsphere ζ]
        exact add_le_add (mul_le_mul_of_nonneg_left (hE ξ) hD)
          (mul_le_mul_of_nonneg_left hinc zero_le_one)
      _ = _ := by ring
  have hEsq : |‖E ξ‖^2 - ‖E ζ‖^2| ≤ δ*D := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hE ξ,hE ζ,hδ]) |>.trans
      ((abs_norm_sub_norm_le _ _).trans hinc)
  have hsq (a : Γ) : (r a)^2 = 1 + 2*⟪a.val,E a⟫_ℝ + ‖E a‖^2 := by
    change ‖Ξ a‖^2 = _
    rw [hu a,norm_add_sq_real,hsphere a]
    ring
  have hS : |(r ξ)^2 - (r ζ)^2| ≤ (5*δ)*D := by
    rw [hsq ξ,hsq ζ, show (1 + 2*⟪ξ.val,E ξ⟫_ℝ + ‖E ξ‖^2) -
        (1 + 2*⟪ζ.val,E ζ⟫_ℝ + ‖E ζ‖^2) =
        2*(⟪ξ.val,E ξ⟫_ℝ - ⟪ζ.val,E ζ⟫_ℝ) + (‖E ξ‖^2 - ‖E ζ‖^2) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    linarith only [hInner,hEsq]
  have hDr : |r ξ - r ζ| ≤ (5*δ)*D := by
    apply le_trans ?_ hS
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (hpos ξ).le (hpos ζ).le)]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith only [hlo ξ,hlo ζ])
  have hi (a : Γ) : 0 < (r a)⁻¹ := inv_pos.mpr (hpos a)
  have hi₂ (a : Γ) : (r a)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (hpos a) (by norm_num)]
    exact (by norm_num : (2 : ℝ)⁻¹ = 1/2) ▸ hlo a
  have hiD : |(r ξ)⁻¹ - (r ζ)⁻¹| ≤ (20*δ)*D := by
    rw [inv_sub_inv' (hpos ξ).ne' (hpos ζ).ne',abs_mul,abs_mul,
      abs_of_pos (hi ξ),abs_of_pos (hi ζ), abs_sub_comm (r ζ) (r ξ)]
    calc
      _ ≤ (2 * ((5*δ)*D)) * 2 :=
        mul_le_mul (mul_le_mul (hi₂ ξ) hDr (abs_nonneg _) (by norm_num)) (hi₂ ζ)
          ((hi ζ).le) (by positivity)
      _ = _ := by ring
  have hiOne : |(r ξ)⁻¹ - 1| ≤ 2*δ := by
    rw [show (1 : ℝ) = (1 : ℝ)⁻¹ by simp, inv_sub_inv' (hpos ξ).ne' one_ne_zero, inv_one,mul_one,
      abs_mul,abs_of_pos (hi ξ),abs_sub_comm 1 (r ξ)]
    exact mul_le_mul (hi₂ ξ) (hb ξ) (abs_nonneg _) (by norm_num)
  have he : (NormedSpace.normalize (Ξ ξ) - ξ.val) - (NormedSpace.normalize (Ξ ζ) - ζ.val) =
      (r ξ)⁻¹ • (E ξ-E ζ) + ((r ξ)⁻¹-1) • (ξ.val-ζ.val) + ((r ξ)⁻¹-(r ζ)⁻¹) • Ξ ζ := by
    change (r ξ)⁻¹ • Ξ ξ - ξ.val - ((r ζ)⁻¹ • Ξ ζ - ζ.val) = _
    rw [show E ξ - E ζ = Ξ ξ - Ξ ζ - (ξ.val - ζ.val) by dsimp only [E]; abel,
      smul_sub,smul_sub,sub_smul,one_smul,sub_smul]
    abel
  rw [dist_eq_norm,he]
  calc
    _ ≤ (‖(r ξ)⁻¹ • (E ξ-E ζ)‖ + ‖((r ξ)⁻¹-1) • (ξ.val-ζ.val)‖) +
        ‖((r ξ)⁻¹-(r ζ)⁻¹) • Ξ ζ‖ := (norm_add_le ..).trans
      (add_le_add_left (norm_add_le ..) _)
    _ ≤ (2*(δ*D) + (2*δ)*D) + ((20*δ)*D)*(3/2) := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (hi ξ),hdist]
      exact add_le_add (add_le_add (mul_le_mul (hi₂ ξ) hinc (norm_nonneg _) (by norm_num))
        (mul_le_mul_of_nonneg_right hiOne hD))
        (mul_le_mul hiD (hhi ζ) (norm_nonneg _) (by positivity))
    _ = _ := by ring

variable [CompactSpace Γ] {chart : NormalizedLinkChart A k} {hsphere : ∀ ξ : Γ, ‖ξ.val‖ = 1}
  {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
  {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {R η : ℝ} {y : Vec n}
  {q : PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)} {χ : SmoothNormalSection A}

/-- The exact frozen ray map covers the original centered cylinder once its
normalized horizontal directions are a regular embedding. There is no further
angular surjectivity requirement. -/
theorem IsFrozenSimonProfile.traceGeometry_of_regularAngularEmbedding
    (h : IsFrozenSimonProfile chart hsphere Φ b v R η y q χ)
    {β : chart.domain} (hβ : (chart.height β).val = v q.label)
    (hreg : RegularAngularLinkEmbedding A (fun ξ => NormedSpace.normalize
      (horizontalLinkTrace chart q.center β (fun a => (χ.val a).val) ξ))) :
    let Ξ := horizontalLinkTrace chart q.center β (fun a => (χ.val a).val)
    (∀ ξ, Ξ ξ ≠ 0) ∧ horizontalSliceCylinder (fderiv ℝ Φ y) Ξ =
      centeredCylinder (fderiv ℝ Φ y) (chart.height (b y)).val := by
  let Ξ := horizontalLinkTrace chart q.center β (fun a => (χ.val a).val)
  let G := straightenedHorizontalDirection (fderiv ℝ Φ y) Ξ
  let θ := linkDirection (chart.height (b y)).val
  have hne (ξ : Γ) : Ξ ξ ≠ 0 := (h.straightenedHorizontalDirection_eq hβ ξ).1
  have hG (ξ : Γ) : G ξ = θ (q.horizontalAngle ξ) := (h.straightenedHorizontalDirection_eq hβ ξ).2
  obtain ⟨hGe,hGs,hGi⟩ := straightenedHorizontalDirection_regularEmbedding A _ Ξ hne
    hreg.1 hreg.2.1 hreg.2.2
  let f : Γ → range θ := fun ξ => ⟨G ξ, q.horizontalAngle ξ, (hG ξ).symm⟩
  let e : Γ → range θ := fun ξ => ⟨θ ξ, mem_range_self ξ⟩
  have he : Topology.IsEmbedding e := Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
    (chart.minimal (b y)).1
  have heSurj : Function.Surjective e := by
    rintro ⟨_,ξ,rfl⟩
    exact ⟨ξ,rfl⟩
  have hfeq : e ∘ q.horizontalAngle = f := funext fun ξ => Subtype.ext (hG ξ).symm
  obtain ⟨B,_⟩ := (chart.minimal (b y)).2.2
  have hof : IsOpenMap f := LinkAtlas.isOpenMap_of_chartwise_immersion A B f (by
    intro i p hp
    exact ⟨(hGs i 1).contDiffAt ((A.param i).open_source.mem_nhds hp),hGi i p hp⟩)
  have hcf : Continuous f := hGe.continuous.subtype_mk _
  have hca : Continuous q.horizontalAngle := he.continuous_iff.mpr (hfeq.symm ▸ hcf)
  have hia : Function.Injective q.horizontalAngle := by
    intro ξ ζ heq
    exact hGe.injective ((hG ξ).trans ((congrArg θ heq).trans (hG ζ).symm))
  have hoa : IsOpenMap q.horizontalAngle :=
    (he.isOpenEmbedding_of_surjective heSurj).isOpenMap_iff.mpr (hfeq.symm ▸ hof)
  exact ⟨hne,(h.horizontalSliceCylinder_eq_iff_surjective hβ).mpr
    (LinkAtlas.surjective_of_continuous_injective_isOpenMap A q.horizontalAngle hca hia hoa)⟩

/-- The decoder's ray-cylinder identity and regular angular embedding follow
from small uniform value and chord estimates for the unnormalized frozen rays. -/
theorem IsFrozenSimonProfile.traceGeometry_of_small_ray_error
    (h : IsFrozenSimonProfile chart hsphere Φ b v R η y q χ)
    {β : chart.domain} (hβ : (chart.height β).val = v q.label) {δ : ℝ} (hδ : 34*δ < 1)
    (hs : ∀ i m, ContDiffOn ℝ (m : ℕ)
      (fun p => horizontalLinkTrace chart q.center β (fun a => (χ.val a).val) (A.param i p))
      (A.param i).source)
    (hvalue : ∀ ξ, ‖horizontalLinkTrace chart q.center β (fun a => (χ.val a).val) ξ - ξ.val‖ ≤ δ)
    (hchord : ∀ ξ ζ, let Ξ := horizontalLinkTrace chart q.center β (fun a => (χ.val a).val)
      dist (Ξ ξ - ξ.val) (Ξ ζ - ζ.val) ≤ δ * dist ξ ζ) :
    let Ξ := horizontalLinkTrace chart q.center β (fun a => (χ.val a).val)
    ((∀ ξ, Ξ ξ ≠ 0) ∧ horizontalSliceCylinder (fderiv ℝ Φ y) Ξ =
      centeredCylinder (fderiv ℝ Φ y) (chart.height (b y)).val) ∧
      RegularAngularLinkEmbedding A (fun ξ => NormedSpace.normalize (Ξ ξ)) := by
  let Ξ := horizontalLinkTrace chart q.center β (fun a => (χ.val a).val)
  have hreg : RegularAngularLinkEmbedding A (fun ξ => NormedSpace.normalize (Ξ ξ)) := by
    apply regularAngularLinkEmbedding_of_chord_bound A _ ?_ hδ
      (normalize_error_chord_bound hsphere Ξ (by linarith only [hδ]) hvalue hchord)
    intro i m p hp
    have hne : Ξ (A.param i p) ≠ 0 := (h.straightenedHorizontalDirection_eq hβ _).1
    have hN : ContDiffAt ℝ (m : ℕ) (NormedSpace.normalize : Vec d → Vec d) (Ξ (A.param i p)) :=
      contDiffAt_normalize hne m
    have hX : ContDiffWithinAt ℝ (m : ℕ) (fun u => Ξ (A.param i u)) (A.param i).source p :=
      hs i m p hp
    have hcomp := ContDiffAt.comp_contDiffWithinAt (g := (NormedSpace.normalize : Vec d → Vec d))
      (f := fun u => Ξ (A.param i u)) p hN hX
    exact hcomp
  exact ⟨h.traceGeometry_of_regularAngularEmbedding hβ hreg,hreg⟩

/-- The small frozen-profile data already used for the Hölder and angular
estimates imply the decoder's angular geometry. The label of the physical
family and the normalized chart must describe the same spherical graph. -/
theorem IsFrozenSimonProfile.traceGeometry_of_model_bounds
    (h : IsFrozenSimonProfile chart hsphere Φ b v R η y q χ)
    {β : chart.domain} (hβ : (chart.height β).val = v q.label)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hgeom : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hlabelU : q.label ∈ U) (C : AnnularChartCover A)
    {r K m : ℝ} (hm : SimonSliceEmbeddingModelBounds C v r K) (hr : r ≤ 1) (hK : 0 ≤ K)
    (hlabelR : q.label ∈ closedBall 0 r) (hm₀ : 0 ≤ m) (ha : ‖q.center‖ ≤ m) (hlabel : ‖q.label‖ ≤ m)
    (hχ : C.angularC2Norm q.normal ≤ ENNReal.ofReal m)
    (hsmall : 34*(C.chordLipschitzConstant*((2+3*K)*m)) < 1) :
    let Ξ := horizontalLinkTrace chart q.center β (fun a => (χ.val a).val)
    ((∀ ξ, Ξ ξ ≠ 0) ∧ horizontalSliceCylinder (fderiv ℝ Φ y) Ξ =
      centeredCylinder (fderiv ℝ Φ y) (chart.height (b y)).val) ∧
      RegularAngularLinkEmbedding A (fun ξ => NormedSpace.normalize (Ξ ξ)) := by
  let Ξ := horizontalLinkTrace chart q.center β (fun a => (χ.val a).val)
  have hΞ (ξ : Γ) : Ξ ξ = q.center + linkDirection (v q.label) ξ +
      linkPolarNormalTransportAt (v q.label) ξ (q.normal ξ) := by
    simp only [Ξ,horizontalLinkTrace,hβ,h.2.2.2.1 ξ]
  have hχs (i : Fin A.count) (j : ℕ) :
      ContDiffOn ℝ (j : ℕ) (fun p => q.normal (A.param i p)) (A.param i).source := by
    simpa only [h.2.2.2.1] using χ.property i j
  have hχval (ξ : Γ) : ‖q.normal ξ‖ ≤ m := (ENNReal.ofReal_le_ofReal_iff hm₀).mp
    ((C.norm_apply_le_angularC2Norm q.normal ξ).trans hχ)
  have hχinc (ξ ζ : Γ) : dist (q.normal ξ) (q.normal ζ) ≤
      (C.chordLipschitzConstant*m)*dist ξ ζ := by
    apply C.dist_le_chordLipschitzConstant_mul q.normal hm₀ hχval ?_ ?_ ξ ζ
    · intro j
      have hsub : ball (C.center j) (C.radius j) ⊆ (A.param (C.index j)).source :=
        (ball_subset_closedBall.trans (closedBall_subset_closedBall
          (by linarith only [(C.good j).1]))).trans (C.good j).2
      exact ((hχs (C.index j) 1).differentiableOn one_ne_zero).mono hsub
    · intro i p hp
      apply (ENNReal.ofReal_le_ofReal_iff hm₀).mp
      have hjet := C.norm_chartJet_le_angularC2Norm q.normal i (ball_subset_closedBall hp) (by decide : 1 ≤ 2)
      rw [norm_iteratedFDeriv_one] at hjet
      exact hjet.trans hχ
  have hlabel₁ := (mem_closedBall_zero_iff.mp hlabelR).trans hr
  have hTc (ξ : Γ) : ‖linkPolarNormalTransportAt (v q.label) ξ‖ ≤ 1+K := by
    apply (hm.transport_norm_le hlabelR ξ).trans
    exact add_le_add_right (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hlabel₁ hK) 1
  have hC : 1 ≤ C.chordLipschitzConstant := C.one_le_chordLipschitzConstant
  have hC₀ : 0 ≤ C.chordLipschitzConstant := zero_le_one.trans hC
  let B := C.chordLipschitzConstant*((2+3*K)*m)
  have hsum : (2+2*K)*m ≤ B := by
    exact (mul_le_mul_of_nonneg_right (by linarith only [hK] : 2+2*K ≤ 2+3*K) hm₀).trans
      (le_mul_of_one_le_left (by positivity) hC)
  have hval (ξ : Γ) : ‖Ξ ξ - ξ.val‖ ≤ B := by
    rw [hΞ ξ, show q.center + linkDirection (v q.label) ξ + linkPolarNormalTransportAt (v q.label) ξ (q.normal ξ) - ξ.val =
      (q.center + (linkDirection (v q.label) ξ - ξ.val)) + linkPolarNormalTransportAt (v q.label) ξ (q.normal ξ) by abel]
    have hdir := (hm.direction_error_le hlabelR ξ).trans (mul_le_mul_of_nonneg_left hlabel hK)
    have htrans := ((linkPolarNormalTransportAt (v q.label) ξ).le_opNorm _).trans
      (mul_le_mul (hTc ξ) (hχval ξ) (norm_nonneg _) (by positivity))
    have he : m + K*m + (1+K)*m = (2+2*K)*m := by ring
    exact ((norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add ha hdir)) htrans)).trans
      (he.le.trans hsum)
  have hinc (ξ ζ : Γ) : dist (Ξ ξ - ξ.val) (Ξ ζ - ζ.val) ≤ B*dist ξ ζ := by
    let V : Point n → C(Γ,Vec d) := fun _ => q.normal
    let g : Point n → Vec d × ↥(linkDegreeOneSubspace A k) := fun _ => (q.center,q.label)
    let p : Point n := (1,0)
    have he (a : Γ) : (simonSlicePoint v V g p a).1 = Ξ a := by
      rw [hΞ a]
      simp only [simonSlicePoint,V,g,p,one_smul]
    have h := dist_slicePoint_angular_error_le (G := 1) (Q := 1) (ε := m) hm hK
      (by norm_num : 0 < p.1) V g hlabelR (by simpa only [one_mul] using hlabel) hlabel₁
      (fun a => by simpa only [p,one_mul,mul_one] using hχval a)
      (fun a a' => by simpa only [p,one_mul] using hχinc a a') ξ ζ
    have hcoef : C.chordLipschitzConstant*(K*1+(1+2*K)*1)*m ≤ B := by
      dsimp only [B]
      have hK' : K*1+(1+2*K)*1 ≤ 2+3*K := by linarith only
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK' hC₀) hm₀
    rw [he ξ,he ζ] at h
    exact (by simpa only [p,one_smul,one_mul] using h :
      dist (Ξ ξ - ξ.val) (Ξ ζ - ζ.val) ≤
        (C.chordLipschitzConstant*(K*1+(1+2*K)*1)*m)*dist ξ ζ).trans
      (mul_le_mul_of_nonneg_right hcoef dist_nonneg)
  refine h.traceGeometry_of_small_ray_error hβ hsmall ?_ hval hinc
  obtain ⟨D,parent,_,_,hDir,hTr,_⟩ := hgeom
  intro i j p hp
  have hArg : ContDiffWithinAt ℝ (j : ℕ) (fun z : Vec l => (q.label,z)) (A.param i).source p :=
    (contDiff_const.prodMk contDiff_id).contDiffWithinAt
  have hMap : MapsTo (fun z : Vec l => (q.label,z)) (A.param i).source (U ×ˢ (A.param i).source) :=
    fun _ hz => ⟨hlabelU,hz⟩
  have hDirp := ((contDiffOn_infty.mp (hDir i) j) _ ⟨hlabelU,hp⟩).comp p hArg hMap
  have hTrp := ((contDiffOn_infty.mp (hTr i) j) _ ⟨hlabelU,hp⟩).comp p hArg hMap
  have hCenter : ContDiffWithinAt ℝ (j : ℕ) (fun _ : Vec l => q.center) (A.param i).source p :=
    contDiffWithinAt_const
  have hΦ := (hCenter.add hDirp).add (hTrp.clm_apply (hχs i j p hp))
  exact hΦ.congr (fun z _ => hΞ (A.param i z)) (hΞ (A.param i p))

omit [CompactSpace Γ] in
/-- For a fixed compatible model and an existing frozen profile Hölder bound,
one excess threshold gives the decoder's ray identity and angular regularity
at every spine point, with the frozen label in the compatibility neighborhood. -/
theorem exists_frozenProfiles_traceGeometry
    (chart : NormalizedLinkChart A k) (hsphere : ∀ ξ : Γ, ‖ξ.val‖ = 1)
    {U O : Set ↥(linkDegreeOneSubspace A k)} {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}
    (hgeom : HasSimonGaugeModelGeometry A hsphere k n U v) (hU : IsOpen U) (hU₀ : 0 ∈ U)
    (hv : v 0 = 0) (hO : IsOpen O) (hO₀ : 0 ∈ O) (hdom : O ⊆ chart.domain)
    (hmatch : ∀ β : chart.domain, β.val ∈ O → (chart.height β).val = v β.val)
    (C : AnnularChartCover A) (H : ℝ) (hH : 0 ≤ H) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {σ τ ε R η : ℝ} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
        {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
        {χ : ball (0 : Vec n) τ → SmoothNormalSection A},
        0 ≤ ε → ε ≤ ε₀ → (∀ y, IsFrozenSimonProfile chart hsphere Φ b v R η y.val (q y) (χ y)) →
        FrozenSimonHolderEstimate A hsphere k (l+1) Φ q χ σ (H*ε) →
        ∀ y, ∃ β : chart.domain, β.val = (q y).label ∧ β.val ∈ O ∧
          let Ξ := horizontalLinkTrace chart (q y).center β (fun a => ((χ y).val a).val)
          ((∀ ξ, Ξ ξ ≠ 0) ∧ horizontalSliceCylinder (fderiv ℝ Φ y.val) Ξ =
            centeredCylinder (fderiv ℝ Φ y.val) (chart.height (b y.val)).val) ∧
            RegularAngularLinkEmbedding A (fun ξ => NormedSpace.normalize (Ξ ξ)) := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  obtain ⟨r, hr, hr₁, hrU, K, hK, hm⟩ := hgeom.exists_sliceEmbeddingModelBounds hU hU₀ hv C
  obtain ⟨s, hs, hsO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hO₀)
  let J := C.angularC2SobolevConstant hsphere
  have hJ : 0 ≤ J := C.angularC2SobolevConstant_nonneg hsphere
  let L := (1+J)*H
  have hL : 0 ≤ L := mul_nonneg (by linarith only [hJ]) hH
  let T := 34*(C.chordLipschitzConstant*((2+3*K)*L))
  have hT : 0 ≤ T := mul_nonneg (by norm_num)
    (mul_nonneg (zero_le_one.trans C.one_le_chordLipschitzConstant)
      (mul_nonneg (by linarith only [hK]) hL))
  let radius := min r (s/2)
  have hrad : 0 < radius := lt_min hr (half_pos hs)
  refine ⟨min (radius/(L+1)) ((1/2)/(T+1)),
    lt_min (div_pos hrad (by positivity)) (div_pos (by norm_num) (by positivity)), ?_⟩
  intro σ τ ε R η Φ b q χ hε hsmall hq hbound y
  let m := L*ε
  have hm₀ : 0 ≤ m := mul_nonneg hL hε
  have hmR : m ≤ radius := by
    have he := (le_div_iff₀ (by positivity : 0 < L+1)).mp (hsmall.trans (min_le_left _ _))
    nlinarith only [he,hε]
  have hsmall' : 34*(C.chordLipschitzConstant*((2+3*K)*m)) < 1 := by
    have he := (le_div_iff₀ (by positivity : 0 < T+1)).mp (hsmall.trans (min_le_right _ _))
    have hTe : T*ε < 1 := by nlinarith only [he,hε]
    rw [show 34*(C.chordLipschitzConstant*((2+3*K)*m)) = T*ε by dsimp only [T,m]; ring]
    exact hTe
  have hHe : H*ε ≤ m := by
    dsimp only [m,L]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg hJ hH]) hε
  have hnormΦ := norm_nonneg (fderiv ℝ Φ y.val)
  have hnormχ := norm_nonneg (smoothLinkSobolev A hsphere (l+1+2) (χ y))
  have hnormA := norm_nonneg ((q y).center)
  have hnormB := norm_nonneg ((q y).label)
  have ha : ‖(q y).center‖ ≤ m := calc
    _ ≤ H*ε := by linarith only [hbound.1 y,hnormΦ,hnormχ,hnormB]
    _ ≤ m := hHe
  have hb : ‖(q y).label‖ ≤ m := calc
    _ ≤ H*ε := by linarith only [hbound.1 y,hnormΦ,hnormχ,hnormA]
    _ ≤ m := hHe
  have hbR : (q y).label ∈ closedBall 0 r :=
    mem_closedBall_zero_iff.mpr (hb.trans (hmR.trans (min_le_left _ _)))
  have hbO : (q y).label ∈ O := hsO (mem_ball_zero_iff.mpr
    ((hb.trans (hmR.trans (min_le_right _ _))).trans_lt (half_lt_self hs)))
  have hχM : C.angularC2Norm (q y).normal ≤ ENNReal.ofReal m :=
    (hbound.angularC2_frozen C (fun z θ => (hq z).2.2.2.1 θ) y).trans
      (ENNReal.ofReal_le_ofReal (by dsimp only [m,L,J]; nlinarith only [mul_nonneg hH hε]))
  let β : chart.domain := ⟨(q y).label,hdom hbO⟩
  exact ⟨β,rfl,hbO,(hq y).traceGeometry_of_model_bounds (hmatch β hbO) hgeom (hrU hbR) C
    hm hr₁ (zero_le_one.trans hK) hbR hm₀ ha hb hχM hsmall'⟩

end Schauder.Analyticity
