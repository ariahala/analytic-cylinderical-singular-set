import Schauder.Estimates.Superlinear.Spectral.SuperlinearSpectralEstimate
import Schauder.Estimates.Superlinear.Spectral.SuperlinearRealSpectral

/-! The weighted spectral estimate for the real angular eigensections. -/

namespace Schauder

open Filter Metric Set
open scoped ENNReal NNReal Topology

noncomputable section

variable {n : ℕ}

/-- The weighted jet components, expressed in real spectral coordinates. -/
def superlinearRealPointSpectralTerm {I : Type*} (term : SuperlinearResolventTerm (Point n))
    (eigen : I → ℝ) (q : Point n → lp (fun _ : I => ℝ) 2) (p : Point n) (i : I) : ℝ :=
  match term with
  | .value => q p i
  | .angular => eigen i * q p i
  | .deriv v => p.1 * dirDeriv v q p i
  | .angularDeriv v => p.1 * √(eigen i) * dirDeriv v q p i
  | .second v w => p.1 ^ 2 * dirDeriv v (dirDeriv w q) p i

private theorem real_superlinearPointSpectralTerm (term : SuperlinearResolventTerm (Point n))
    (eigen : ℕ → ℝ) {q : Point n → RealAngularModes} {p : Point n}
    (hq : ContDiffAt ℝ 2 q p) (i : ℕ) :
    (superlinearPointSpectralTerm term eigen (realAngularToComplex ∘ q) p i).re =
      superlinearRealPointSpectralTerm term eigen q p i := by
  let L := realAngularToComplex.toContinuousLinearMap
  have h₁ (v : Point n) {x : Point n} (hx : DifferentiableAt ℝ q x) :
      dirDeriv v (realAngularToComplex ∘ q) x = realAngularToComplex (dirDeriv v q x) := by
    change fderiv ℝ (L ∘ q) x v = L (fderiv ℝ q x v)
    rw [L.fderiv_comp_left hx, ContinuousLinearMap.comp_apply]
  have h₂ (v w : Point n) : dirDeriv v (dirDeriv w (realAngularToComplex ∘ q)) p =
      realAngularToComplex (dirDeriv v (dirDeriv w q) p) := by
    have hEq : dirDeriv w (realAngularToComplex ∘ q) =ᶠ[𝓝 p] L ∘ dirDeriv w q :=
      (hq.eventually (by norm_num)).mono fun x hx => h₁ w (hx.differentiableAt (by norm_num))
    have hDiff : DifferentiableAt ℝ (dirDeriv w q) p :=
      ((hq.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
        (by norm_num)
    change fderiv ℝ (dirDeriv w (realAngularToComplex ∘ q)) p v = L (fderiv ℝ (dirDeriv w q) p v)
    rw [hEq.fderiv_eq, L.fderiv_comp_left hDiff, ContinuousLinearMap.comp_apply]
  cases term <;> simp only [superlinearPointSpectralTerm, superlinearRealPointSpectralTerm,
    Function.comp_apply, h₁ _ (hq.differentiableAt (by norm_num)), h₂, realAngularToComplex_apply,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The real spine coefficients for a forcing trace. -/
def superlinearRealSpectralSpineValue {gap : ℝ} (hgap : 0 < gap) (eigen : ℕ → ℝ)
    (heigen : ∀ i, gap ≤ eigen i) (G : Vec n → RealAngularModes)
    (j : SuperlinearSpineComponent n) (y : Vec n) : RealAngularModes :=
  match j with
  | .value => -angularRealPart (superlinearAngularInverse hgap eigen heigen (realAngularToComplex (G y)))
  | .angular => -G y
  | _ => 0

private theorem angularRealPart_superlinearSpectralSpineValue {gap : ℝ} (hgap : 0 < gap)
    (eigen : ℕ → ℝ) (heigen : ∀ i, gap ≤ eigen i) (G : Vec n → CountableAngularModes)
    (j : SuperlinearSpineComponent n) (y : Vec n) :
    angularRealPart (superlinearSpectralSpineValue hgap eigen heigen G j y) =
      superlinearRealSpectralSpineValue hgap eigen heigen (angularRealPart ∘ G) j y := by
  cases j <;> simp only [superlinearSpectralSpineValue, superlinearRealSpectralSpineValue,
    Function.comp_apply, map_neg, map_zero]
  congr 1
  apply lp.ext
  funext i
  simp only [angularRealPart_apply, superlinearAngularInverse_apply, ← Complex.ofReal_inv,
    realAngularToComplex_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The full spectral estimate for real angular modes, with the same uniform
constant and the same spine limits as in the complex Fourier calculation. -/
theorem exists_superlinear_weighted_real_spectral_estimate (k n : ℕ) {α : ℝ≥0}
    (hα₀ : 0 < α) (hα₁ : α < 1) {γ gap : ℝ} (hαγ : (α : ℝ) < γ)
    (hgap : gap = γ * (γ + k)) :
    let hgap₀ : 0 < gap := hgap.symm ▸ mul_pos (α.coe_nonneg.trans_lt hαγ)
      (add_pos_of_pos_of_nonneg (α.coe_nonneg.trans_lt hαγ) (Nat.cast_nonneg k))
    ∃ C : ℝ≥0, ∀ (eigen : ℕ → ℝ) (heigen : ∀ i, gap ≤ eigen i)
      {q Aq f : Point n → RealAngularModes} {Manchor Mbound : ℝ≥0},
      ContDiffOn ℝ 2 q (cylinder n 1) →
      (∀ p ∈ cylinder n 1, ‖q p‖ ≤ (Mbound : ℝ)) →
      (∀ p ∈ cylinder n 1, p.1 * ‖q p‖ ≤ (Manchor : ℝ)) →
      cylHolder α 1 f < ⊤ →
      (∀ p ∈ cylinder n 1, ∀ i, Aq p i = eigen i * q p i) →
      (∀ p ∈ cylinder n 1, normalizedSuperlinearBase k q p = f p + Aq p) →
      let M := (cylHolder α 1 f).toNNReal + Manchor
      ∃ G : Vec n → RealAngularModes,
        (∀ y ∈ ball (0 : Vec n) 1, has_spine_value 1 f y (G y)) ∧
        ∀ j : SuperlinearSpineComponent n, ∃ H : Point n → RealAngularModes,
          (∀ p ∈ cylinder n (1 / 2), ∀ i, H p i = superlinearRealPointSpectralTerm j.term eigen q p i) ∧
          (∀ p ∈ cylinder n (1 / 2), ‖H p‖ ≤ (↑(C * M) : ℝ)) ∧
          (∀ p ∈ cylinder n (1 / 2), ∀ q ∈ cylinder n (1 / 2),
            ‖H p - H q‖ ≤ (↑(C * M) : ℝ) * jointDist p q ^ (α : ℝ)) ∧
          (∀ p ∈ cylinder n (1 / 2), ‖H p -
            superlinearRealSpectralSpineValue hgap₀ eigen heigen G j p.2‖ ≤
              (↑(C * M) : ℝ) * p.1 ^ (α : ℝ)) ∧
          (∀ y ∈ ball (0 : Vec n) (1 / 2), has_spine_value (1 / 2) H y
            (superlinearRealSpectralSpineValue hgap₀ eigen heigen G j y)) := by
  intro hgap₀
  obtain ⟨C, hC⟩ := exists_superlinear_weighted_spectral_estimate k n hα₀ hα₁ hαγ hgap
  refine ⟨C, ?_⟩
  intro eigen heigen q Aq f Ma Mb hq hsize hanchor hf hgraph heq M
  let L := realAngularToComplex.toContinuousLinearMap
  have hU : IsOpen (cylinder n 1) := isOpen_Ioo.prod isOpen_ball
  have hfEq : cylHolder α 1 (realAngularToComplex ∘ f) = cylHolder α 1 f := by
    simp only [cylHolder, cylSup, Function.comp_apply, ← map_sub, LinearIsometry.norm_map]
  have hbase (p : Point n) (hp : p ∈ cylinder n 1) :
      normalizedSuperlinearBase k (realAngularToComplex ∘ q) p =
        realAngularToComplex (f p) + realAngularToComplex (Aq p) := by
    change normalizedSuperlinearBase k (L ∘ q) p = L (f p) + L (Aq p)
    rw [normalizedSuperlinearBase_comp_clm L k (hq.contDiffAt (hU.mem_nhds hp)), heq p hp, map_add]
  obtain ⟨G, hG, _, hH⟩ := hC eigen heigen (q := realAngularToComplex ∘ q)
    (Aq := realAngularToComplex ∘ Aq) (f := realAngularToComplex ∘ f)
    (Manchor := Ma) (Mbound := Mb) (L.contDiff.comp_contDiffOn hq)
    (fun p hp => by simpa only [Function.comp_apply, LinearIsometry.norm_map] using hsize p hp)
    (fun p hp => by simpa only [Function.comp_apply, LinearIsometry.norm_map] using hanchor p hp)
    (by rwa [hfEq]) (fun p hp => (realAngularToComplex_graph_iff eigen).mpr (hgraph p hp)) hbase
  simp only [hfEq] at hH
  refine ⟨angularRealPart ∘ G, ?_, ?_⟩
  · intro y hy
    have h := angularRealPart.continuous.continuousAt.tendsto.comp (hG y hy)
    simpa only [has_spine_value, Function.comp_def, angularRealPart_realAngularToComplex] using h
  · intro j
    obtain ⟨H, hcoeff, hsize, hinc, hdecay, htrace⟩ := hH j
    refine ⟨angularRealPart ∘ H, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp i
      have hp' : p ∈ cylinder n 1 :=
        ⟨⟨hp.1.1, hp.1.2.trans (by norm_num)⟩,
          ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hp.2⟩
      simpa only [Function.comp_apply, angularRealPart_apply, hcoeff p hp i] using
        real_superlinearPointSpectralTerm j.term eigen (hq.contDiffAt (hU.mem_nhds hp')) i
    · intro p hp
      exact (norm_angularRealPart_apply_le (H p)).trans (hsize p hp)
    · intro p hp z hz
      change ‖angularRealPart (H p) - angularRealPart (H z)‖ ≤ _
      rw [← map_sub]
      exact (norm_angularRealPart_apply_le _).trans (hinc p hp z hz)
    · intro p hp
      change ‖angularRealPart (H p) -
        superlinearRealSpectralSpineValue hgap₀ eigen heigen (angularRealPart ∘ G) j p.2‖ ≤ _
      rw [← angularRealPart_superlinearSpectralSpineValue hgap₀ eigen heigen G j p.2, ← map_sub]
      exact (norm_angularRealPart_apply_le _).trans (hdecay p hp)
    · intro y hy
      rw [← angularRealPart_superlinearSpectralSpineValue hgap₀ eigen heigen G j y]
      exact angularRealPart.continuous.continuousAt.tendsto.comp (htrace y hy)

end

end Schauder
