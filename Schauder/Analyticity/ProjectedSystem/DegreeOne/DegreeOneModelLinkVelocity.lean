import Schauder.Analyticity.Deduction.TangentCylinderRecovery.LinkNormalizedFamilyMomentVelocity
import Schauder.Geometry.Link.Spectral.LinkOrderOneSpectralComparison

/-! # Jacobi fields from differentiation of the normalized link family -/

namespace Schauder.Analyticity

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology NNReal

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- Angular velocity of the actual spherical link family at the zero label. -/
noncomputable def modelDegreeOneVelocity (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ)
    (θ : Γ) : ↥(linkDegreeOneSubspace A k) →L[ℝ] Vec d :=
  fderiv ℝ (fun b => linkDirection (v b) θ) 0

/-- At the normalized Hölder family's origin its spherical differential is a
smooth eigenfield with the original parameter as its order-zero jet. -/
theorem normalizedFamily_modelDegreeOneVelocity_eigenfield
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {α : ℝ≥0} (hα : α ≤ 1)
    (V : ↥(linkDegreeOneSubspace A k) → linkNormalHolderHeightSpace C α)
    (hv : holderHeightSection C (V 0) = 0)
    (hV : HasFDerivAt V (linkDegreeOneHolderInclusion C hsphere k hα) 0)
    (hd : ∀ θ : Γ, DifferentiableAt ℝ (fun a => linkDirection (holderHeightSection C (V a)) θ) 0)
    (b : ↥(linkDegreeOneSubspace A k)) :
    ∃ w : SmoothNormalSection A, satisfies_link_eigen_equation A ((k : ℝ)-1) w ∧
      (smoothLinkSobolev A hsphere 0 w).val = b.val ∧
      ∀ θ, modelDegreeOneVelocity (fun a => holderHeightSection C (V a)) θ b = (w.val θ).val := by
  obtain ⟨w,heig,hpar,hpath,_⟩ := exists_smooth_modelLinkVelocity C hsphere k hα V hv hV b
  have hw : (smoothLinkSobolev A hsphere 0 w).val ∈ linkDegreeOneSubspace A k := by
    rw [← SetLike.mem_coe, coe_linkDegreeOneSubspace_eq_linkEigenJets A hsphere k]
    exact ⟨w,heig,ae_smoothLinkSobolev A hsphere w⟩
  have hproj := (normalizedLinkParameter_iff_projection hsphere w b).mp hpar
  have hp := (linkDegreeOneSubspace A k).orthogonalProjectionOnto_mem_subspace_eq_self
    ⟨(smoothLinkSobolev A hsphere 0 w).val,hw⟩
  refine ⟨w,heig,congrArg Subtype.val (hp.symm.trans hproj),?_⟩
  intro θ
  have hline : HasDerivAt (fun t : ℝ => t • b) b 0 := by
    simpa only [id_eq,one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const b
  exact ((hd θ).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (zero_smul ℝ b).symm).unique (hpath θ)

end Schauder.Analyticity
