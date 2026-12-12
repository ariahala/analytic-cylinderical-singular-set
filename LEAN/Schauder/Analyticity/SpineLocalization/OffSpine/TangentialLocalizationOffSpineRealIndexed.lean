import Schauder.Analyticity.SpineLocalization.OffSpine.TangentialLocalizationOffSpineWeighted
import Schauder.Estimates.Superlinear.Spectral.RealAngularDiagonalTransport
import Schauder.Estimates.Superlinear.Spectral.SuperlinearRealSpectral

/-!
# The off-spine weighted estimate in real spectral coordinates
-/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Laplacian NNReal Topology

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {I : Type*}

/-- Coefficients of the off-spine weighted jet in a real angular basis. -/
def superlinearRealWeightedSpectralTerm (term : SuperlinearResolventTerm V) (eigen : I → ℝ)
    (e : V) (q : V → lp (fun _ : I => ℝ) 2) (x : V) (i : I) : ℝ :=
  superlinearRadius e x ^ term.baseOrder * (match term with
  | .value => q x i
  | .deriv v => fderiv ℝ q x v i
  | .angular => eigen i * q x i
  | .second v w => fderiv ℝ (fun y => fderiv ℝ q y w) x v i
  | .angularDeriv v => √(eigen i) * fderiv ℝ q x v i)

private theorem re_superlinearWeightedSpectralTerm_comp (embed : I ↪ ℕ)
    (L : lp (fun _ : I => ℝ) 2 →L[ℝ] CountableAngularModes)
    (hL : ∀ (z : lp (fun _ : I => ℝ) 2) i, L z (embed i) = (z i : ℂ))
    (term : SuperlinearResolventTerm V) (Λ : ℕ → ℝ) (eigen : I → ℝ)
    (hΛ : ∀ i, Λ (embed i) = eigen i) (e : V)
    {q : V → lp (fun _ : I => ℝ) 2} {x : V} (hq : ContDiffAt ℝ 2 q x) (i : I) :
    (superlinearWeightedSpectralTerm term Λ e (L ∘ q) x (embed i)).re =
      superlinearRealWeightedSpectralTerm term eigen e q x i := by
  have h₁ (v : V) {y : V} (hy : DifferentiableAt ℝ q y) :
      fderiv ℝ (L ∘ q) y v = L (fderiv ℝ q y v) := by
    rw [L.fderiv_comp_left hy, ContinuousLinearMap.comp_apply]
  have h₂ (v w : V) : fderiv ℝ (fun y => fderiv ℝ (L ∘ q) y w) x v =
      L (fderiv ℝ (fun y => fderiv ℝ q y w) x v) := by
    have hEq : (fun y => fderiv ℝ (L ∘ q) y w) =ᶠ[𝓝 x] L ∘ (fun y => fderiv ℝ q y w) :=
      (hq.eventually (by norm_num)).mono fun _ hy => h₁ w (hy.differentiableAt (by norm_num))
    have hDiff : DifferentiableAt ℝ (fun y => fderiv ℝ q y w) x :=
      ((hq.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
        (by norm_num)
    rw [hEq.fderiv_eq, L.fderiv_comp_left hDiff, ContinuousLinearMap.comp_apply]
  cases term <;> simp only [superlinearWeightedSpectralTerm, superlinearSpectralTerm,
    superlinearRealWeightedSpectralTerm, Function.comp_apply, h₁ _ (hq.differentiableAt (by norm_num)),
    h₂, hL, hΛ, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Zero padding, complexification, and restriction preserve the off-spine weighted
estimate for any real angular index embedded in the natural numbers. -/
theorem exists_uniform_superlinear_offSpine_weighted_indexed_estimate
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (φ : ContDiffBump (0 : V)) (k : ℕ)
    {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (e : OrthonormalBasis ι ℝ V) (i₀ : ι) (terms : κ → SuperlinearResolventTerm V) :
    let v := e i₀
    let S := ball (0 : V) (1 / 8)
    ∃ C : ℝ≥0, ∀ (I : Type*) (embed : I ↪ ℕ) (eigen : I → ℝ), (∀ i, 0 ≤ eigen i) →
      ∀ (p : V) {ρ : ℝ}, 0 < ρ → ρ ≤ superlinearRadius v p →
        ∀ {q Aq f : V → lp (fun _ : I => ℝ) 2} {M G : ℝ≥0},
          let T := fun x : V => p + ρ • x
          let U := ball p (ρ * (1 / 8))
          let ratio : ℝ≥0 := (ρ / superlinearRadius v p).toNNReal
          ContDiffOn ℝ 2 q U →
          (∀ x ∈ U, ‖q x‖ ≤ M) →
          HolderBoundOn α S (fun x => f (T x)) G →
          (∀ x ∈ U, ∀ i, Aq x i = eigen i * q x i) →
          (∀ x ∈ U, superlinearRadius v x ^ 2 • Δ q x +
            fderiv ℝ q x ((((k : ℝ) + 1) * superlinearRadius v x) • v) = f x + Aq x) →
          ∀ j, ∃ F : ball (0 : V) (1 / 16) → lp (fun _ : I => ℝ) 2,
            (∀ x i, F x i = superlinearRealWeightedSpectralTerm (terms j) eigen v q (T x) i) ∧
            (∀ x, ‖F x‖ ≤ (C * (G + (ratio ^ 2)⁻¹ * M) : ℝ≥0)) ∧
            HolderWith (C * (G + (ratio ^ 2)⁻¹ * M)) α F := by
  intro v S
  obtain ⟨C, hC⟩ := exists_uniform_superlinear_offSpine_weighted_estimate φ k hα₀ hα₁ e i₀ terms
  refine ⟨C, ?_⟩
  intro I embed eigen heigen p ρ hρ hρp q Aq f M G T U ratio hq hM hf hGraph hEq j
  obtain ⟨Λ, P, _, hΛ, hΛon, _, hP, _, _, _, hdiag⟩ :=
    exists_realAngularDiagonalTransport embed eigen 0 heigen
  obtain ⟨R, hR, hRnorm⟩ := exists_realAngularRestrict embed
  let E : lp (fun _ : I => ℝ) 2 →ₗᵢ[ℝ] CountableAngularModes := realAngularToComplex.comp P
  let L := E.toContinuousLinearMap
  have hL (z : lp (fun _ : I => ℝ) 2) (i : I) : L z (embed i) = (z i : ℂ) := by
    change realAngularToComplex (P z) (embed i) = _
    rw [realAngularToComplex_apply, hP]
  have hfE : HolderBoundOn α S (fun x => E (f (T x))) G := by
    refine ⟨fun x hx => ?_, ?_⟩
    · change ‖E (f (T x))‖ ≤ _
      rw [E.norm_map]
      exact hf.norm_le x hx
    · intro x hx y hy
      change edist (E (f (T x))) (E (f (T y))) ≤ _
      rw [E.isometry.edist_eq]
      exact hf.holder x hx y hy
  have hEqE (x : V) (hx : x ∈ U) : superlinearRadius v x ^ 2 • Δ (L ∘ q) x +
      fderiv ℝ (L ∘ q) x ((((k : ℝ) + 1) * superlinearRadius v x) • v) =
        L (f x) + L (Aq x) := by
    have hAt := hq.contDiffAt (isOpen_ball.mem_nhds hx)
    rw [hAt.laplacian_CLM_comp_left (l := L), L.fderiv_comp_left (hAt.differentiableAt (by norm_num)),
      ContinuousLinearMap.comp_apply]
    let a : ℝ := superlinearRadius v x ^ 2
    let w : V := (((k : ℝ) + 1) * superlinearRadius v x) • v
    change a • L (Δ q x) + L (fderiv ℝ q x w) = _
    calc
      _ = L (a • Δ q x + fderiv ℝ q x w) := by simp only [map_add, map_smul]
      _ = _ := by
        rw [show a • Δ q x + fderiv ℝ q x w = f x + Aq x from hEq x hx, map_add]
  obtain ⟨F, hF, hSize, hHolder⟩ := hC Λ hΛ p hρ hρp (q := L ∘ q) (Aq := L ∘ Aq)
    (f := L ∘ f) (M := M) (G := G) (L.contDiff.comp_contDiffOn hq)
    (fun x hx => by
      change ‖E (q x)‖ ≤ _
      rw [E.norm_map]
      exact hM x hx) hfE
    (fun x hx => (realAngularToComplex_graph_iff Λ).mpr (hdiag (q x) (Aq x) (hGraph x hx))) hEqE j
  let D := R.comp angularRealPart
  have hD (z : CountableAngularModes) : ‖D z‖ ≤ ‖z‖ := by
    change ‖R (angularRealPart z)‖ ≤ ‖z‖
    exact (by simpa only [one_mul] using R.le_of_opNorm_le hRnorm (angularRealPart z) :
      ‖R (angularRealPart z)‖ ≤ ‖angularRealPart z‖).trans (norm_angularRealPart_apply_le z)
  refine ⟨D ∘ F, ?_, fun x => (hD (F x)).trans (hSize x), ?_⟩
  · intro x i
    have hx : T x ∈ U := mapsTo_exceptional_rescale_ball p hρ (1 / 8)
      (ball_subset_ball (by norm_num : (1 / 16 : ℝ) ≤ 1 / 8) x.property)
    change R (angularRealPart (F x)) i = _
    rw [hR, angularRealPart_apply, hF]
    exact re_superlinearWeightedSpectralTerm_comp embed L hL (terms j) Λ eigen hΛon v
      (hq.contDiffAt (isOpen_ball.mem_nhds hx)) i
  · intro x y
    have hed : edist (D (F x)) (D (F y)) ≤ edist (F x) (F y) := by
      simp only [edist_dist, dist_eq_norm, ← map_sub]
      exact ENNReal.ofReal_le_ofReal (hD (F x - F y))
    exact hed.trans (hHolder x y)

end

end Schauder.Analyticity
