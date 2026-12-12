import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderQuasilinearRemainder
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyMinimalGraphHolderEstimate

/-! # The lower-jet norm on a curvature chart core -/

namespace Schauder.Analyticity

open Metric TauCeti
open scoped NNReal

variable {d l : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

/-- The lower jets entering the quasilinear curvature map have Hölder norm at
most four times the enlarged-chart `C²` bound. -/
theorem norm_holderChartLowJetL_represented_le
    (C : AnnularChartCover A) (hα : α ≤ 1) (v : NormalSection Γ)
    (V : linkNormalHolderHeightSpace C α) (j : Fin C.count)
    (hrep : ∀ p : C.heightChartOpens j, V.val j p = (v (A.param (C.index j) p)).val)
    {η : ℝ} (hη : 0 ≤ η)
    (hsmall : ∀ (m : Fin 3), ∀ q ∈ closedBall (C.center j) (2 * C.radius j),
      ‖iteratedFDeriv ℝ (m : ℕ) (fun p => (v (A.param (C.index j) p)).val) q‖ < η) :
    ‖holderChartLowJetL (Ω := C.heightChartOpens j) (convex_ball _ _) hα (C.coreToHeight j)
      (show LipschitzWith 1 (C.coreToHeight j) from
        (show Isometry (C.coreToHeight j) from fun _ _ => rfl).lipschitzWith)
      (V.val j)‖ ≤ 4 * η := by
  let u := V.val j
  let ι := C.coreToHeight j
  have hι : LipschitzWith 1 ι := (show Isometry ι from fun _ _ => rfl).lipschitzWith
  let Z := holderChartLowJetL (Ω := C.heightChartOpens j) (convex_ball _ _) hα ι hι u
  have hsub : C.curvatureChartCore j ⊆ closedBall (C.center j) (2 * C.radius j) :=
    closedBall_subset_closedBall (by linarith only [(C.good j).1])
  have hv (q : Vec l) (hq : q ∈ C.curvatureChartCore j) :
      ContDiffAt ℝ 2 (fun p => (v (A.param (C.index j) p)).val) q :=
    (u.contDiffOn (fun p => (hrep p).symm)).contDiffAt
      ((C.heightChartOpens j).isOpen.mem_nhds (ι ⟨q, hq⟩).property)
  obtain ⟨W, D, hW, hD, hWnorm, hDnorm⟩ := exists_holderFields_linkChartFirstJet_of_c2_section_bound
    (C.index j) (K := C.curvatureChartCore j) (convex_closedBall _ _) hα v hv hη
    (fun m q hq => hsmall m q (hsub hq))
  have he : Z = (W, D) := by
    apply Prod.ext
    · apply HolderSpace.ext
      intro q
      change HolderSpace.compLipschitzL ι hι (holderHeightChartValueL (convex_ball _ _) hα u) q = _
      rw [HolderSpace.compLipschitzL_apply]
      exact (holderHeightChartValueL_apply (Ω := C.heightChartOpens j) (convex_ball _ _) hα u (ι q)).trans
        ((hrep (ι q)).trans (hW q).symm)
    · funext a
      apply HolderSpace.ext
      intro q
      change HolderSpace.compLipschitzL ι hι (holderHeightChartPartialL (convex_ball _ _) hα a u) q = _
      rw [HolderSpace.compLipschitzL_apply]
      exact (holderHeightChartPartialL_apply _ hα a u (fun y => (hrep y).symm) (ι q)).trans (hD a q).symm
  change ‖Z‖ ≤ 4 * η
  rw [he]
  exact max_le hWnorm hDnorm

/-- The chartwise lower-jet estimate for the canonical height of a smooth section. -/
theorem norm_holderChartLowJetL_smoothLinkHolderHeight_le
    (C : AnnularChartCover A) (hα : α ≤ 1) (v : SmoothNormalSection A)
    {η : ℝ} (hη : 0 ≤ η) (j : Fin C.count)
    (hsmall : ∀ (m : Fin 3), ∀ q ∈ closedBall (C.center j) (2 * C.radius j),
      ‖iteratedFDeriv ℝ (m : ℕ) (fun p => (v.val (A.param (C.index j) p)).val) q‖ < η) :
    ‖holderChartLowJetL (Ω := C.heightChartOpens j) (convex_ball _ _) hα (C.coreToHeight j)
      (show LipschitzWith 1 (C.coreToHeight j) from
        (show Isometry (C.coreToHeight j) from fun _ _ => rfl).lipschitzWith)
      ((smoothLinkHolderHeight C hα v).val j)‖ ≤ 4 * η := by
  exact norm_holderChartLowJetL_represented_le C hα v.val (smoothLinkHolderHeight C hα v) j
    (smoothLinkHolderHeight_apply C hα v j) hη hsmall

end Schauder.Analyticity
