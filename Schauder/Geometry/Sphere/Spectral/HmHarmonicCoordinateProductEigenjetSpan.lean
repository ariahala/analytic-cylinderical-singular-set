import Schauder.Geometry.Sphere.Spectral.HmHarmonicCoordinateProductModeSpan
import Schauder.Geometry.Sphere.Spectral.HmHarmonicCoordinateProductValueDensity
import Schauder.Geometry.Sphere.LowModes.HmLinearAmbientModes
import Schauder.Geometry.Sphere.Spectral.HmHighGradientEigenjetRealization
import Schauder.Geometry.Sphere.Spectral.HmHighRotatedGradientEigenjetRealization
import Schauder.Geometry.Sphere.Spectral.HmNonzeroEigenjetHigh
import Schauder.Geometry.Sphere.Spectral.HmSmoothEigenjets

open private Schauder.hm_highGradient_polynomial_contDiff
  from Schauder.Geometry.Sphere.Spectral.HmHighGradientEigenjetRealization
open private MvPolynomial.laplacian from Schauder.Geometry.Sphere.Polynomials.HmHarmonicRadialPowerLaplacian
open private Schauder.hmMode_degree_zero from Schauder.Geometry.Sphere.Spectral.HmHarmonicCoordinateProductModeSpan
open private Schauder.hm_correction_pderiv_isHomogeneous from Schauder.Geometry.Sphere.Polynomials.HmCoordinateHarmonicCorrection
open private Schauder.hm_polynomial_hasFDerivAt_coordinates from Schauder.Geometry.Sphere.Polynomials.HmPolynomialAngularMomentumEval
open private Schauder.hm_cp_weighted_add Schauder.hm_cp_weighted_zero
  from Schauder.Geometry.Sphere.Spectral.HmHarmonicCoordinateProductValueDensity
open private Schauder.hm_rotatedGradient_lower_rep Schauder.hm_rotatedGradient_scale_rep
  from Schauder.Geometry.Sphere.Spectral.HmHighRotatedGradientEigenjetRealization

namespace Schauder

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

private def hm_cpEigen_grad (K : MvPolynomial (Fin 3) ℝ) (θ : hmSphere) : Vec 3 :=
  WithLp.toLp 2 (fun i : Fin 3 => MvPolynomial.eval (fun j => θ.val j) (K.pderiv i))

private theorem hm_cpEigen_grad_zero {K : MvPolynomial (Fin 3) ℝ}
    (hK : K.IsHomogeneous 0) (θ : hmSphere) : hm_cpEigen_grad K θ = 0 := by
  ext i
  change MvPolynomial.eval (fun j => θ.val j) (K.pderiv i) = 0
  rw [Schauder.hmMode_degree_zero hK, MvPolynomial.pderiv_C, map_zero]

private theorem hm_cpEigen_grad_one {K : MvPolynomial (Fin 3) ℝ}
    (hK : K.IsHomogeneous 1) :
    ∃ c : Vec 3, ∀ θ : hmSphere, hm_cpEigen_grad K θ = c := by
  refine ⟨WithLp.toLp 2 (fun i : Fin 3 => (K.pderiv i).coeff 0), fun θ => ?_⟩
  ext i
  change MvPolynomial.eval (fun j => θ.val j) (K.pderiv i) = (K.pderiv i).coeff 0
  have hi : (K.pderiv i).IsHomogeneous 0 :=
    Schauder.hm_correction_pderiv_isHomogeneous (Nat.le_refl 1) i K hK
  conv_lhs => rw [Schauder.hmMode_degree_zero hi, MvPolynomial.eval_C]

private theorem hm_cpEigen_fderiv_gradient (K : MvPolynomial (Fin 3) ℝ) (θ : hmSphere) :
    WithLp.toLp 2 (fun i : Fin 3 =>
      fderiv ℝ (fun x : Vec 3 => MvPolynomial.eval (fun j => x j) K)
        θ.val (EuclideanSpace.single i 1)) = hm_cpEigen_grad K θ := by
  ext i
  obtain ⟨D, hD, hcoord⟩ := Schauder.hm_polynomial_hasFDerivAt_coordinates K θ.val
  change fderiv ℝ (fun x : Vec 3 => MvPolynomial.eval (fun j => x j) K)
    θ.val (EuclideanSpace.single i 1) = _
  rw [hD.fderiv]
  exact hcoord i

set_option maxHeartbeats 1000000 in
/-- A represented harmonic coordinate product belongs to the span of the
low modes and the high eigenjets at their spherical eigenvalues. -/
theorem LinkAtlas.hmHarmonicCoordinateProduct_valueJet_mem_span_low_smooth_high
    (P : LinkAtlas 2 hmSphere) (m : ℕ) (p : MvPolynomial (Fin 3) ℝ)
    (hp : p.IsHomogeneous m) (hlap : MvPolynomial.laplacian p = 0)
    (a : Fin 3) (v : LinkJetL2 P 0)
    (hv : ∀ t : LinkJetIndex P 0, ∀ᵐ x ∂(volume : Measure (Vec 2)),
      (v t) x = hmWeightedJet P
        (fun θ => (MvPolynomial.eval (fun i => θ.val i) p) •
          hmTangentProjection θ (EuclideanSpace.single a 1)) t x) :
    v ∈ Submodule.span ℝ (hmLowJets P ∪
      {w : LinkJetL2 P 0 | ∃ (j : ℕ) (b : HmSobolev P 0),
        2 ≤ j ∧ w = b.val ∧ b ∈ hmSmoothEigenjets P (((j : ℝ) * ((j : ℝ) + 1)) - 2)}) := by
  let S : Submodule ℝ (LinkJetL2 P 0) := Submodule.span ℝ (hmLowJets P ∪
    {w : LinkJetL2 P 0 | ∃ (j : ℕ) (b : HmSobolev P 0),
      2 ≤ j ∧ w = b.val ∧ b ∈ hmSmoothEigenjets P (((j : ℝ) * ((j : ℝ) + 1)) - 2)})
  let Rep (U : hmSphere → Vec 3) (w : LinkJetL2 P 0) : Prop :=
    ∀ t : LinkJetIndex P 0, ∀ᵐ x ∂(volume : Measure (Vec 2)),
      (w t) x = hmWeightedJet P U t x
  let modes : Set (hmSphere → Vec 3) := {U | ∃ (j : ℕ) (K : MvPolynomial (Fin 3) ℝ),
    K.IsHomogeneous j ∧ MvPolynomial.laplacian K = 0 ∧
      (U = (fun θ => hmTangentProjection θ (hm_cpEigen_grad K θ)) ∨
        U = (fun θ => hmRotationMode (hm_cpEigen_grad K θ) θ))}
  change v ∈ S

  have hzero : ∃ w ∈ S, Rep 0 w := by
    refine ⟨0, S.zero_mem, fun t => ?_⟩
    have hz : ∀ᵐ x ∂(volume : Measure (Vec 2)), ((0 : LinkJetL2 P 0) t) x = 0 := by
      change ∀ᵐ x ∂(volume : Measure (Vec 2)),
        (0 : Lp (Vec 3) 2 (volume : Measure (Vec 2))) x = 0
      exact Lp.coeFn_zero (Vec 3) 2 (volume : Measure (Vec 2))
    filter_upwards [hz] with x hx
    rw [hx, Schauder.hm_cp_weighted_zero]

  have hlow (U : hmSphere → Vec 3)
      (hmode : (∃ c : Vec 3, U = fun θ => hmTangentProjection θ c) ∨
        (∃ c : Vec 3, U = hmRotationMode c)) : ∃ w ∈ S, Rep U w := by
    have hlift : ∃ z : LinkJetL2 P 2, ∀ t : LinkJetIndex P 2,
        ∀ᵐ x ∂(volume : Measure (Vec 2)), (z t) x = hmWeightedJet P U t x := by
      rcases hmode with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · obtain ⟨z, _, hz⟩ := P.exists_hmTranslation_tangentSobolev_two c
        exact ⟨z, hz⟩
      · obtain ⟨z, hz⟩ := P.exists_hmRotation_tangentSobolev_two c
        exact ⟨z.val, hz⟩
    obtain ⟨z, hz⟩ := hlift
    let w := hmLowerJet P (Nat.zero_le 2) z
    have hw : Rep U w := Schauder.hm_rotatedGradient_lower_rep P z U hz
    refine ⟨w, ?_, hw⟩
    apply Submodule.subset_span
    left
    unfold hmLowJets
    first
    | exact ⟨U, hmode, hw⟩
    | exact ⟨U, hw, hmode⟩
    | rcases hmode with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · exact Or.inl ⟨c, hw⟩
      · exact Or.inr ⟨c, hw⟩
    | rcases hmode with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · exact ⟨c, Or.inl hw⟩
      · exact ⟨c, Or.inr hw⟩

  have hgen (U : hmSphere → Vec 3) (hU : U ∈ modes) : ∃ w ∈ S, Rep U w := by
    obtain ⟨j, K, hK, hLap, hkind⟩ := hU
    by_cases hj : 2 ≤ j
    · let F (x : Vec 3) := MvPolynomial.eval (fun k => x k) K
      let W (θ : hmSphere) := hmTangentProjection θ
        (WithLp.toLp 2 (fun i : Fin 3 => fderiv ℝ F θ.val (EuclideanSpace.single i 1)))
      let R (θ : hmSphere) := hmRotationMode (W θ) θ
      have hF (a : ℕ) : ContDiff ℝ a F := (Schauder.hm_highGradient_polynomial_contDiff K).of_le le_top
      obtain ⟨htan, hsmooth⟩ := hm_ambient_gradient_modes_tangent_and_chart_smooth P F hF
      change ∀ θ : hmSphere, ⟪W θ, θ.val⟫_ℝ = 0 ∧ ⟪R θ, θ.val⟫_ℝ = 0 at htan
      change ∀ (i : Fin P.count) (a : ℕ),
        ContDiffOn ℝ a (fun p => W ((P.param i) p)) (P.param i).source ∧
        ContDiffOn ℝ a (fun p => R ((P.param i) p)) (P.param i).source at hsmooth
      rcases hkind with rfl | rfl
      · obtain ⟨u, b, hrep, hLower, hgraph⟩ :=
          P.exists_hmHighGradientEigenjet j hj K hK hLap
        have hfield :
            (fun θ : hmSphere => hmTangentProjection θ
              (WithLp.toLp 2 (fun i : Fin 3 =>
                fderiv ℝ (fun x : Vec 3 => MvPolynomial.eval (fun k => x k) K)
                  θ.val (EuclideanSpace.single i 1)))) =
              (fun θ => hmTangentProjection θ (hm_cpEigen_grad K θ)) :=
          funext fun θ => congrArg (hmTangentProjection θ) (hm_cpEigen_fderiv_gradient K θ)
        have hrep₀ := Schauder.hm_rotatedGradient_lower_rep P u.val _ hrep
        rw [hLower, hfield] at hrep₀
        refine ⟨b.val, ?_, hrep₀⟩
        apply Submodule.subset_span
        right
        exact ⟨j, b, hj, rfl, u, W, hLower, hgraph,
          fun θ => (htan θ).1, fun i a => (hsmooth i a).1, hrep⟩
      · obtain ⟨u, r, hrep, hscaledLower, hgraph⟩ :=
          P.exists_hmHighRotatedGradientEigenjet j hj K hK hLap
        let eigenvalue : ℝ := (j : ℝ) * ((j : ℝ) + 1) - 2
        have hjR : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        have hprod := mul_nonneg (sub_nonneg.mpr hjR)
          (show 0 ≤ (j : ℝ) + 3 by linarith only [hjR])
        have hgap : 4 ≤ eigenvalue := by
          change 4 ≤ (j : ℝ) * ((j : ℝ) + 1) - 2
          nlinarith only [hprod]
        have hne : eigenvalue ≠ 0 := by linarith only [hgap]
        -- The rotated realization returns the scaled output, not the value jet.
        let b : HmSobolev P 0 := eigenvalue⁻¹ • r
        have hr : r.val = eigenvalue • hmLowerJet P (Nat.zero_le 2) u.val := hscaledLower
        have hLower : hmLowerJet P (Nat.zero_le 2) u.val = b.val := by
          change hmLowerJet P (Nat.zero_le 2) u.val = eigenvalue⁻¹ • r.val
          rw [hr, smul_smul, inv_mul_cancel₀ hne, one_smul]
        have hscale : eigenvalue • b = r := by
          change eigenvalue • (eigenvalue⁻¹ • r) = r
          rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
        have hrep₀ := Schauder.hm_rotatedGradient_lower_rep P u.val _ hrep
        rw [hLower] at hrep₀
        refine ⟨b.val, ?_, hrep₀⟩
        apply Submodule.subset_span
        right
        have hgraph' : has_hm_angular_image P (s := 0) u (eigenvalue • b) := by
          rw [hscale]
          exact hgraph
        have hR : R = fun θ => hmRotationMode (hm_cpEigen_grad K θ) θ := by
          funext θ
          change hmRotationMode (hmTangentProjection θ
            (WithLp.toLp 2 (fun i : Fin 3 => fderiv ℝ F θ.val (EuclideanSpace.single i 1)))) θ = _
          rw [show WithLp.toLp 2 (fun i : Fin 3 => fderiv ℝ F θ.val (EuclideanSpace.single i 1)) =
            hm_cpEigen_grad K θ from hm_cpEigen_fderiv_gradient K θ]
          exact (hm_linear_ambient_mode_identification θ (hm_cpEigen_grad K θ)).2
        exact ⟨j, b, hj, rfl, u, R, hLower, hgraph', fun θ => (htan θ).2,
          fun i a => (hsmooth i a).2, by simpa only [hR, hm_cpEigen_grad] using hrep⟩
    · have hj' : j = 0 ∨ j = 1 := by omega
      rcases hj' with rfl | rfl
      · have hUzero : U = 0 := by
          rcases hkind with rfl | rfl
          · funext θ
            rw [hm_cpEigen_grad_zero hK θ]
            change hmTangentProjection θ 0 = 0
            simp [hmTangentProjection]
          · funext θ
            rw [hm_cpEigen_grad_zero hK θ]
            change hmRotationMode 0 θ = 0
            ext i
            fin_cases i <;> simp [hmRotationMode]
        rw [hUzero]
        exact hzero
      · obtain ⟨c, hc⟩ := hm_cpEigen_grad_one hK
        apply hlow U
        rcases hkind with rfl | rfl
        · exact Or.inl ⟨c, funext fun θ => congrArg (hmTangentProjection θ) (hc θ)⟩
        · refine Or.inr ⟨c, funext fun θ => ?_⟩
          -- The rotation convention is c × θ, so no sign change is needed.
          have hprojection := congrArg (fun w => hmRotationMode (hmTangentProjection θ w) θ)
            (hc θ)
          simpa only [(hm_linear_ambient_mode_identification θ (hm_cpEigen_grad K θ)).2,
            (hm_linear_ambient_mode_identification θ c).2] using hprojection

  have hliftSpan (U : hmSphere → Vec 3) (hU : U ∈ Submodule.span ℝ modes) :
      ∃ w ∈ S, Rep U w := by
    induction hU using Submodule.span_induction with
    | mem U hU => exact hgen U hU
    | zero => exact hzero
    | add U V _ _ hU hV =>
        obtain ⟨w, hw, hwrep⟩ := hU
        obtain ⟨z, hz, hzrep⟩ := hV
        refine ⟨w + z, S.add_mem hw hz, fun t => ?_⟩
        have hadd : ∀ᵐ x ∂(volume : Measure (Vec 2)),
            ((w + z) t) x = (w t) x + (z t) x := by
          change ∀ᵐ x ∂(volume : Measure (Vec 2)),
            (w t + z t) x = (w t) x + (z t) x
          exact Lp.coeFn_add _ _
        filter_upwards [hadd, hwrep t, hzrep t] with x hx hwx hzx
        rw [hx, hwx, hzx, Schauder.hm_cp_weighted_add]
    | smul c U _ hU =>
        obtain ⟨w, hw, hwrep⟩ := hU
        refine ⟨c • w, S.smul_mem c hw, ?_⟩
        exact Schauder.hm_rotatedGradient_scale_rep P w U c hwrep

  let U : hmSphere → Vec 3 := fun θ =>
    MvPolynomial.eval (fun i => θ.val i) p •
      hmTangentProjection θ (EuclideanSpace.single a 1)
  have hU : U ∈ Submodule.span ℝ modes :=
    hm_harmonic_coordinate_product_mem_mode_span m p hp hlap a
  obtain ⟨w, hw, hwrep⟩ := hliftSpan U hU
  have hwv : w = v := by
    apply WithLp.ofLp_injective
    funext t
    apply Lp.ext
    filter_upwards [hwrep t, hv t] with x hx hx'
    exact hx.trans hx'.symm
  exact hwv ▸ hw

/-- A represented harmonic coordinate product belongs to the span of the
low modes and the high eigenjets at their spherical eigenvalues. -/
theorem LinkAtlas.hmHarmonicCoordinateProduct_valueJet_mem_span_low_high
    (P : LinkAtlas 2 hmSphere) (m : ℕ) (p : MvPolynomial (Fin 3) ℝ)
    (hp : p.IsHomogeneous m) (hlap : MvPolynomial.laplacian p = 0)
    (a : Fin 3) (v : LinkJetL2 P 0)
    (hv : ∀ t : LinkJetIndex P 0, ∀ᵐ x ∂(volume : Measure (Vec 2)),
      (v t) x = hmWeightedJet P
        (fun θ => (MvPolynomial.eval (fun i => θ.val i) p) •
          hmTangentProjection θ (EuclideanSpace.single a 1)) t x) :
    v ∈ Submodule.span ℝ (hmLowJets P ∪
      {w : LinkJetL2 P 0 | ∃ (j : ℕ) (u : HmSobolev P 2) (b : HmSobolev P 0),
        2 ≤ j ∧ w = b.val ∧
        hmLowerJet P (show 0 ≤ 2 by decide) u.val = b.val ∧
        has_hm_angular_image P (s := 0) u
          (((j : ℝ) * ((j : ℝ) + 1) - 2) • b)}) := by
  refine (Submodule.span_mono ?_)
    (P.hmHarmonicCoordinateProduct_valueJet_mem_span_low_smooth_high m p hp hlap a v hv)
  intro w hw
  rcases hw with hlow | ⟨j, b, hj, hvalue, u, U, hlower, hgraph, _, _, _⟩
  · exact Or.inl hlow
  · exact Or.inr ⟨j, u, b, hj, hvalue, hlower, hgraph⟩

end

end Schauder
