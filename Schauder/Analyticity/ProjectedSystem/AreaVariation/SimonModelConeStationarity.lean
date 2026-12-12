import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyHolderJacobiGreen
import Schauder.Geometry.Link.Jacobi.LinkTranslationCodazziTrace

/-! # Stationarity of the model cone for horizontal accelerations -/

namespace Schauder.Analyticity

open MeasureTheory Bundle TauCeti.Manifold
open scoped InnerProductSpace Manifold ContDiff
open private ambientHessianTrace_apply_of_contMDiff from Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyHolderJacobiGreen

noncomputable section
variable {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)

/-- On a minimal spherical link the vector Laplacian of the embedding is
minus the link dimension times the position vector. -/
theorem modelLink_ambientHessianTrace_position (hmin : is_minimal_spherical_link A)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) (p : (A.param i).source) :
    A.ambientHessianTrace i (fun x => (A.param i x).val) p.val = -(l:ℝ) • (A.param i p.val).val := by
  let x := A.param i
  let G := linkChartMetric x p.val
  let B := fun a b => linkSecondFormCoordChart x a b p.val
  let P : Vec d := (x p.val).val
  have hsum (f : Fin l × Fin l → Vec d) :
      (∑ I : Fin 2 → Fin l, f (I 0,I 1)) = ∑ a : Fin l, ∑ b : Fin l, f (a,b) :=
    (Fintype.sum_equiv (finTwoArrowEquiv (Fin l)).symm f (fun I => f (I 0,I 1)) (fun ⟨_,_⟩ => rfl)).symm.trans
      (Fintype.sum_prod_type f)
  have hH (a b : Fin l) : chartPartial a (linkChartVector x b) p.val -
      ∑ c, linkChristoffel x p.val a b c • linkChartVector x c p.val = B a b + (-G a b) • P := by
    rw [A.chartPartial_linkChartVector_eq hs p.property]
    abel
  have hmin' : ∑ a : Fin l, ∑ b : Fin l, G⁻¹ a b • B a b = 0 :=
    (A.linkMeanCurvatureTrace_eq_coord i p).symm.trans (hmin.2.2 i p)
  have hinv : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G (A.posDef_chartMetric p.property).det_pos.ne'.isUnit
  have hrow (a : Fin l) : ∑ b, G⁻¹ a b * G a b = 1 := by
    have he := congrArg (fun M : Matrix (Fin l) (Fin l) ℝ => M a a) hinv
    have hsym (b : Fin l) : G a b = G b a := real_inner_comm _ _
    calc
      _ = ∑ b, G⁻¹ a b * G b a := Finset.sum_congr rfl fun b _ => congrArg (G⁻¹ a b * ·) (hsym b)
      _ = 1 := by simpa only [Matrix.mul_apply,Matrix.one_apply_eq] using he
  change (∑ I : Fin 2 → Fin l, G⁻¹ (I 0) (I 1) • (chartPartial (I 0) (linkChartVector x (I 1)) p.val -
    ∑ c, linkChristoffel x p.val (I 0) (I 1) c • linkChartVector x c p.val)) = -(l:ℝ) • P
  simp only [hH]
  rw [hsum (fun ab => G⁻¹ ab.1 ab.2 • (B ab.1 ab.2 + (-G ab.1 ab.2) • P))]
  simp only [smul_add,smul_smul,Finset.sum_add_distrib,hmin',zero_add,mul_neg,← Finset.sum_smul,
    Finset.sum_neg_distrib,hrow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem modelLink_scalarLaplacian_position (hmin : is_minimal_spherical_link A)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (θ : Γ) (a : Fin d) :
    A.scalarLaplacian (fun z : Γ => z.val a) θ = -(l:ℝ) * θ.val a := by
  let _ := A.chartedSpace
  obtain ⟨i,hi⟩ := A.covers θ
  let p : (A.param i).source := ⟨(A.param i).symm θ,(A.param i).map_target hi⟩
  have hθ : A.param i p = θ := (A.param i).right_inv hi
  rw [← hθ,← ambientHessianTrace_apply_of_contMDiff A Subtype.val
    (A.contMDiff_subtype_val.of_le (by simp)) p.property a]
  exact congrArg (fun w : Vec d => w a) (modelLink_ambientHessianTrace_position A hmin hs i p)

/-- The angular part of the first variation, applied to an arbitrary scalar
component of the horizontal acceleration, is its radial pairing times the
link dimension. The angular integral uses the induced link volume. -/
theorem modelLink_integral_gradient_position (hmin : is_minimal_spherical_link A)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (a : Fin d) (f : Γ → ℝ)
    (hf : letI := A.chartedSpace; ContMDiff (𝓘(ℝ, Vec l)) 𝓘(ℝ) 1 f) :
    letI := A.chartedSpace
    letI := A.isManifold
    letI : RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ) := ⟨A.inducedMetric.toRiemannianMetric⟩
    ∫ θ, inner ℝ (mgradient (𝓘(ℝ,Vec l)) f θ) (mgradient (𝓘(ℝ,Vec l)) (fun z : Γ => z.val a) θ) ∂A.riemannianVolume =
      (l:ℝ) * ∫ θ, f θ * θ.val a ∂A.riemannianVolume := by
  let := A.chartedSpace
  let := A.isManifold
  let : RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ) := ⟨A.inducedMetric.toRiemannianMetric⟩
  let := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
  let := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ,Vec l)) (n := ∞) (F := Vec l)
    (V := fun θ : Γ => TangentSpace (𝓘(ℝ,Vec l)) θ)
  let : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let z := fun θ : Γ => θ.val a
  have hz : ContMDiff (𝓘(ℝ,Vec l)) 𝓘(ℝ) 2 z :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contMDiff.comp (A.contMDiff_subtype_val.of_le (by simp))
  have h := TauCeti.Manifold.integral_mul_laplaceBeltrami hf (HasCompactSupport.of_compactSpace f) hz
  change (∫ θ, f θ * A.scalarLaplacian z θ ∂A.riemannianVolume) = -_ at h
  have he (θ : Γ) : f θ * A.scalarLaplacian z θ = -(l:ℝ) * (f θ * θ.val a) := by
    rw [modelLink_scalarLaplacian_position A hmin hs]; ring
  simp_rw [he] at h
  rw [integral_const_mul,neg_mul,neg_inj] at h
  exact h.symm

end
end Schauder.Analyticity
