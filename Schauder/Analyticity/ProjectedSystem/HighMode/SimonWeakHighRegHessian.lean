import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighRegTraceSobolev
import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationTrial

/-! # The order-preserving angular Laplacian of a weak high-mode height -/

namespace Schauder.Analyticity

open Filter MeasureTheory Set
open scoped InnerProductSpace

noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) {R : ℝ}

/-- Tracing the tensor in the weak cone chart equations produces the actual
normal Laplacian of the divided height in the original angular Sobolev space. -/
theorem traceLinkTensorCLM_hessianBlock (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (hm : 2 ≤ s)
    (T : SimonWeakTranslationTrial A k n s R) {p : Point n} (hp : p ∈ cylinder n R)
    (i : Fin A.count) :
    let h := T.angularHessian p - metricLinkTensorCLM A hs s (dirDeriv (radialDir n) T.height p)
    ∀ᵐ x ∂(volume : Measure (Vec l)), x ∈ A.integrationCell i →
      linkJetComponent A (traceLinkTensorCLM A hs s h) 0 (Nat.zero_le s) i Fin.elim0 x =
        ∑ a : Fin d, linkJetComponent A (T.divided p) 2 hm i (fun _ => a) x := by
  intro h
  let v := metricLinkTensorCLM A hs s (dirDeriv (radialDir n) T.height p)
  let C (a : Fin d) (W : LinkTensorSobolev A 2 s) := linkTensorValueComponent A W i (fun _ => a)
  rw [linkJetComponent_traceLinkTensorCLM]
  have hd (a : Fin d) : ∀ᵐ x ∂(volume : Measure (Vec l)), C a h x = C a (T.angularHessian p) x - C a v x :=
    Lp.coeFn_sub (C a (T.angularHessian p)) (C a v)
  have hmetric (a : Fin d) := linkTensorValueComponent_metricLinkTensorCLM A hs
    (dirDeriv (radialDir n) T.height p) i (fun _ => a)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun a : Fin d => C a h),ae_all_iff.mpr hd,
    ae_all_iff.mpr hmetric,T.blocks hm p hp i] with x hsum hdiff hmet hblocks
  intro hx
  refine hsum.trans (Finset.sum_congr rfl fun a _ => ?_)
  rw [hdiff a]
  change linkTensorValueComponent A (T.angularHessian p) i (fun _ => a) x -
    linkTensorValueComponent A v i (fun _ => a) x = _
  rw [(hblocks hx).2.2 (fun _ => a),hmet a hx,add_sub_cancel_right]
  rfl

end
end Schauder.Analyticity
