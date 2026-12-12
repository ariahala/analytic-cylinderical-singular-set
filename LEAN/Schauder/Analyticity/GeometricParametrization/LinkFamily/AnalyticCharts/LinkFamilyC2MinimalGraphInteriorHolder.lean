import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkChartGradientHolder
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkChartHessianHolder
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyC2MinimalGraphWeakEquation

/-! # Interior Hölder regularity of the Hessian of a C² minimal link graph -/

namespace Schauder.Analyticity

open Metric Set
open scoped Gradient NNReal

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- A single threshold on the compact chart core suffices for balls in any
compact subset where the competitor has small first jet. -/
theorem exists_c2MinimalLinkGraph_interior_holder_hessian_on_compact_subset
    (A : LinkAtlas l Γ) (hmin : is_minimal_spherical_link A) (i : Fin A.count)
    {K : Set (Vec l)} (hK : IsCompact K) (hsub : K ⊆ (A.param i).source) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {S : Set (Vec l)}, IsCompact S → S ⊆ K →
      ∀ (v : NormalSection Γ), isC2MinimalLinkGraph A v →
      let u := fun x => (v (A.param i x)).val
      (∀ x ∈ S, ‖u x‖ < δ ∧ ‖fderiv ℝ u x‖ < δ) →
      ∀ (c : Vec l) (r : ℝ), 0 < r → ball c (3 * r) ⊆ S →
        ∀ {β : ℝ≥0}, 0 < β → β < 1 →
          ∃ H : ℝ≥0, HolderOnWith H β (iteratedFDeriv ℝ 2 u) (closedBall c r) := by
  cases l with
  | zero =>
    refine ⟨1, zero_lt_one, ?_⟩
    intro S hS hSK v hv u hs c r hr hball β hβ hβ1
    have hpoint : (closedBall c r).Subsingleton := fun _ _ _ _ => Subsingleton.elim _ _
    exact ⟨0, Set.Subsingleton.holderOnWith hpoint _ _ _⟩
  | succ n =>
    obtain ⟨δ, lam, Λ, hδ, hlam, _, h⟩ := exists_c2MinimalLinkGraph_weak_height_equation_on_compact_subset A hmin i hK hsub
    refine ⟨δ, hδ, ?_⟩
    intro S hS hSK v hv u hsmall c r hr hball β hβ hβ1
    let a := fun (m j : Fin (n + 1)) (x : Vec (n + 1)) =>
      (linkChartMetric (linkNormalGraphChart A v i) x)⁻¹ m j
    let F := c2MinimalLinkGraphChartRHS A v i
    obtain ⟨hb, ha, hF, hw⟩ := h hS hSK v hv hsmall
    have hinner : closedBall c r ⊆ ball c (3 * r) := closedBall_subset_ball (by linarith)
    have hmid : ball c (2 * r) ⊆ S := (ball_subset_ball (by linarith : 2 * r ≤ 3 * r)).trans hball
    have hu : ContDiffOn ℝ 2 u (A.param i).source := (hv.2.2 i).1
    apply exists_holderOnWith_hessian_of_chartPartial_gradients
      (fun x hx => hu.contDiffAt ((A.param i).open_source.mem_nhds (hsub (hSK (hball (hinner hx))))))
    intro j k
    let L : Vec d →L[ℝ] ℝ := EuclideanSpace.proj j
    have hz := (L.contDiff.comp_contDiffOn hu).mono (hball.trans (hSK.trans hsub))
    have hf := L.contDiff.comp_contDiffOn (hF.mono hball)
    exact exists_holderOnWith_gradient_chartPartial_of_weak_equation (a := a) (F := fun x => L (F x))
      hr hlam k hz (fun m b => (ha m b).mono hball) hf
      (fun x hx => hb x (hball (hinner hx))) (fun hφ hc hs =>
        (hw L k).2 isOpen_ball hmid hφ hc hs) hβ hβ1

/-- The full ambient Hessian of a C² minimal normal height is β-Hölder on
interior chart balls, for every `0 < β < 1`. A single first-jet threshold
works for all competitors, balls, and exponents on the compact chart core.
The Hölder constant may depend on the height, ball, and exponent. -/
theorem exists_c2MinimalLinkGraph_interior_holder_hessian
    (A : LinkAtlas l Γ) (hmin : is_minimal_spherical_link A) (i : Fin A.count)
    {K : Set (Vec l)} (hK : IsCompact K) (hsub : K ⊆ (A.param i).source) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (v : NormalSection Γ), isC2MinimalLinkGraph A v →
      let u := fun x => (v (A.param i x)).val
      (∀ x ∈ K, ‖u x‖ < δ ∧ ‖fderiv ℝ u x‖ < δ) →
      ∀ (c : Vec l) (r : ℝ), 0 < r → ball c (3 * r) ⊆ K →
        ∀ {β : ℝ≥0}, 0 < β → β < 1 →
          ∃ H : ℝ≥0, HolderOnWith H β (iteratedFDeriv ℝ 2 u) (closedBall c r) := by
  obtain ⟨δ, hδ, h⟩ :=
    exists_c2MinimalLinkGraph_interior_holder_hessian_on_compact_subset A hmin i hK hsub
  exact ⟨δ, hδ, h hK Subset.rfl⟩

end

end Schauder.Analyticity
