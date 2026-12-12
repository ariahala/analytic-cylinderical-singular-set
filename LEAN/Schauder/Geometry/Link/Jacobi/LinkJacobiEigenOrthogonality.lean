import Schauder.Geometry.Link.Jacobi.LinkJacobiGreen
import Schauder.Geometry.Link.Jets.LinkJetInnerProduct

namespace Schauder

open MeasureTheory
open scoped InnerProductSpace

/-- Distinct Jacobi eigenvalues give orthogonal smooth order-zero jets. -/
theorem inner_eq_zero_of_mem_linkEigenJets {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {μ ν : ℝ} (hμν : μ ≠ ν) {v w : LinkJetL2 A 0}
    (hv : v ∈ linkEigenJets A μ) (hw : w ∈ linkEigenJets A ν) :
    ⟪v, w⟫_ℝ = 0 := by
  rcases hv with ⟨u, huEq, huRep⟩
  rcases hw with ⟨z, hzEq, hzRep⟩

  have hskew :
      (∫ θ : Γ,
        (let i := (A.covers θ).choose
         let p : (A.param i).source :=
           ⟨(A.param i).symm θ, (A.param i).map_target (A.covers θ).choose_spec⟩
         ⟪linkJacobiAt A u i p, (z.val θ).val⟫_ℝ -
           ⟪(u.val θ).val, linkJacobiAt A z i p⟫_ℝ) ∂A.riemannianVolume) =
        ∫ θ, ((ν - μ) * ⟪(u.val θ).val, (z.val θ).val⟫_ℝ) ∂A.riemannianVolume := by
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro θ
    let i := (A.covers θ).choose
    let p : (A.param i).source :=
      ⟨(A.param i).symm θ, (A.param i).map_target (A.covers θ).choose_spec⟩
    have hθ : A.param i p.val = θ :=
      (A.param i).right_inv (A.covers θ).choose_spec
    have huJ : linkJacobiAt A u i p = -(μ • (u.val θ).val) := by
      have h := congrArg (fun x : Vec d => -x) (huEq i p)
      rw [hθ] at h
      simpa only [neg_neg] using h
    have hzJ : linkJacobiAt A z i p = -(ν • (z.val θ).val) := by
      have h := congrArg (fun x : Vec d => -x) (hzEq i p)
      rw [hθ] at h
      simpa only [neg_neg] using h
    change
      ⟪linkJacobiAt A u i p, (z.val θ).val⟫_ℝ -
        ⟪(u.val θ).val, linkJacobiAt A z i p⟫_ℝ =
        (ν - μ) * ⟪(u.val θ).val, (z.val θ).val⟫_ℝ
    rw [huJ, hzJ]
    simp only [inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right]
    ring

  have hGreen := A.integral_linkJacobiAt_pairing_sub_eq_zero hsphere u z
  rw [hskew, integral_const_mul] at hGreen
  have hneq : ν - μ ≠ 0 := sub_ne_zero.mpr (Ne.symm hμν)
  have hint :
      (∫ θ, ⟪(u.val θ).val, (z.val θ).val⟫_ℝ ∂A.riemannianVolume) = 0 :=
    (mul_eq_zero.mp hGreen).resolve_left hneq
  have hpair := inner_smoothLinkJet_zero A u z v w huRep hzRep
  rw [hpair]
  exact hint

end Schauder
