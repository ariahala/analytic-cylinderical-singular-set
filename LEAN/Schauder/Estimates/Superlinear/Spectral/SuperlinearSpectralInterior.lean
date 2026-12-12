import Schauder.Estimates.Superlinear.Interior.SuperlinearInteriorEstimate
import Schauder.Estimates.Superlinear.Spectral.SuperlinearSpectralEquation

/-! The variable-coefficient estimate on the full countable angular spectrum. -/

namespace Schauder

open Metric
open scoped ContDiff Laplacian NNReal

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The angular spectral Hilbert space after normalizing the eigenvectors in the
spectral norm. -/
abbrev CountableAngularModes := lp (fun _ : ℕ => ℂ) 2

/-- The coefficients of the five interior outputs. Membership in the angular Hilbert
space for these coefficients follows from the uniform estimate. -/
def superlinearSpectralTerm (term : SuperlinearResolventTerm V) (eigen : ℕ → ℝ)
    (u : V → CountableAngularModes) (x : V) (i : ℕ) : ℂ :=
  match term with
  | .value => u x i
  | .deriv v => (fderiv ℝ u x v) i
  | .angular => (eigen i : ℂ) * u x i
  | .second v w => (fderiv ℝ (fun y => fderiv ℝ u y w) x v) i
  | .angularDeriv v => ((√(eigen i) : ℝ) : ℂ) * (fderiv ℝ u x v) i

/-- The interior estimate on the full countable angular spectrum. The hypothesis on
Au is membership in the graph of the diagonal angular operator, as in the manuscript.
In particular, representation of the mixed square-root term follows from the estimate. -/
theorem exists_uniform_superlinear_spectral_interior_estimate
    {ι κ : Type*} [Fintype ι] [Fintype κ] (φ : ContDiffBump (0 : V))
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (e : OrthonormalBasis ι ℝ V) (i₀ : ι) (terms : κ → SuperlinearResolventTerm V)
    {aMin : ℝ≥0} (haMin : 0 < aMin) (L B : ℝ≥0) {r R : ℝ}
    (zInner zOuter : V) (hr : 0 < r) (hsep : r + dist zInner zOuter < R) :
    ∃ C : ℝ≥0, ∀ (eigen : ℕ → ℝ), (∀ i, 0 ≤ eigen i) →
      ∀ {u Au g : V → CountableAngularModes} {a b : V → ℝ} {M G : ℝ≥0},
        (∀ x ∈ ball zOuter R, (aMin : ℝ) ≤ a x) → LipschitzOnWith L a (ball zOuter R) →
        HolderBoundOn α (ball zOuter R) b B → ContDiffOn ℝ 2 u (ball zOuter R) →
        (∀ x ∈ ball zOuter R, ‖u x‖ ≤ M) → HolderBoundOn α (ball zOuter R) g G →
        (∀ x ∈ ball zOuter R, ∀ i, Au x i = (eigen i : ℂ) * u x i) →
        (∀ x ∈ ball zOuter R, Δ u x + b x • fderiv ℝ u x (e i₀) - a x • Au x = g x) →
        ∀ k, ∃ f : ball zInner r → CountableAngularModes,
          (∀ x i, f x i = superlinearSpectralTerm (terms k) eigen u x i) ∧
          (∀ x, ‖f x‖ ≤ (C * (M + G) : ℝ≥0)) ∧ HolderWith (C * (M + G)) α f := by
  let r₀ := r + dist zInner zOuter
  have hsub : ball zInner r ⊆ ball zOuter r₀ := ball_subset_ball' le_rfl
  have hr₀ : 0 < r₀ := hr.trans_le (le_add_of_nonneg_right dist_nonneg)
  obtain ⟨C, hC⟩ := exists_uniform_superlinear_interior_estimate φ hα0 hα1 e i₀ terms haMin L B hr₀ hsep
  refine ⟨C, ?_⟩
  intro eigen heigen u Au g a b M G haMin' ha hb hu hM hG hAu heq k
  have hproj (m : ℕ) :
      HolderBoundOn α (ball zInner r)
        (fun x => (WithLp.toLp 2 (fun i : Fin m => superlinearSpectralTerm (terms k) eigen u x i) :
          AngularModes m)) (C * (M + G)) := by
    let P := (angularTruncate m).restrictScalars ℝ
    let uₘ : V → AngularModes m := angularTruncate m ∘ u
    let gₘ : V → AngularModes m := angularTruncate m ∘ g
    have huₘ : ContDiffOn ℝ 2 uₘ (ball zOuter R) := P.contDiff.comp_contDiffOn hu
    have hMₘ (x : V) (hx : x ∈ ball zOuter R) : ‖uₘ x‖ ≤ (M : ℝ) :=
      (norm_angularTruncate_apply_le m (u x)).trans (hM x hx)
    have hGₘ : HolderBoundOn α (ball zOuter R) gₘ G :=
      ⟨fun x hx => (norm_angularTruncate_apply_le m (g x)).trans (hG.norm_le x hx),
        Schauder.HolderOnWith.angularTruncate hG.holder m⟩
    have heqₘ (x : V) (hx : x ∈ ball zOuter R) :
        Δ uₘ x + b x • fderiv ℝ uₘ x (e i₀) -
          a x • angularScale (fun i : Fin m => eigen i) (uₘ x) = gₘ x :=
      superlinearEquation_angularTruncate m eigen (e i₀)
        ((hu x hx).contDiffAt (isOpen_ball.mem_nhds hx)) (hAu x hx) (heq x hx)
    have hfinite := hC (fun i : Fin m => eigen i) (fun i => heigen i) zOuter
      haMin' ha hb huₘ hMₘ hGₘ heqₘ k
    refine (hfinite.mono_set hsub).congr ?_
    intro x hx
    have hxW := ball_subset_ball hsep.le (hsub hx)
    apply PiLp.ext
    intro i
    exact superlinearFrozenTerm_angularTruncate_apply m eigen (terms k)
      ((hu x hxW).contDiffAt (isOpen_ball.mem_nhds hxW)) i
  exact exists_lp_two_holderWith_of_finite_projections (superlinearSpectralTerm (terms k) eigen u)
    (fun m x hx => (hproj m).norm_le x hx) (fun m => (hproj m).holder)

end

end Schauder
