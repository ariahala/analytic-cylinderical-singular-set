import Schauder.Estimates.Superlinear.Spectral.SuperlinearRealEstimate
import Schauder.Estimates.Superlinear.Spectral.RealAngularDiagonalTransport

/-! The spectral estimate on an angular index embedded in the natural numbers. -/

namespace Schauder

open Filter Metric Set
open scoped ENNReal NNReal Topology

open private traceLift_dirDeriv_comp_clm traceLift_dirDeriv_dirDeriv_comp_clm
  from Schauder.Estimates.Superlinear.Spine.SuperlinearTraceLiftJets

variable {n : ℕ} {I : Type*}

/-- The limiting value of each weighted spectral row at the spine. -/
noncomputable def superlinearRealSpineCoefficient (eigen : I → ℝ)
    (G : Vec n → lp (fun _ : I => ℝ) 2) (j : SuperlinearSpineComponent n) (y : Vec n) (i : I) : ℝ :=
  match j with
  | .value => -(eigen i)⁻¹ * G y i
  | .angular => -G y i
  | _ => 0

private theorem superlinearRealSpectralSpineValue_apply {gap : ℝ} (hgap : 0 < gap)
    (eigen : ℕ → ℝ) (hEigen : ∀ i, gap ≤ eigen i) (G : Vec n → RealAngularModes)
    (j : SuperlinearSpineComponent n) (y : Vec n) (i : ℕ) :
    superlinearRealSpectralSpineValue hgap eigen hEigen G j y i =
      superlinearRealSpineCoefficient eigen G j y i := by
  cases j <;> simp only [superlinearRealSpectralSpineValue, superlinearRealSpineCoefficient,
    lp.coeFn_neg, Pi.neg_apply, lp.coeFn_zero, Pi.zero_apply, angularRealPart_apply,
    superlinearAngularInverse_apply, realAngularToComplex_apply, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, Complex.ofReal_re, neg_mul]

private theorem superlinearRealPointSpectralTerm_pad (e : I ↪ ℕ)
    (P : lp (fun _ : I => ℝ) 2 →ₗᵢ[ℝ] RealAngularModes)
    (hP : ∀ (z : lp (fun _ : I => ℝ) 2) i, P z (e i) = z i)
    (eigen : I → ℝ) (Λ : ℕ → ℝ) (hΛ : ∀ i, Λ (e i) = eigen i)
    (term : SuperlinearResolventTerm (Point n)) {q : Point n → lp (fun _ : I => ℝ) 2}
    {p : Point n} (hq : ContDiffAt ℝ 2 q p) (i : I) :
    superlinearRealPointSpectralTerm term Λ (P ∘ q) p (e i) =
      superlinearRealPointSpectralTerm term eigen q p i := by
  let L := P.toContinuousLinearMap
  have h₁ (v : Point n) : dirDeriv v (P ∘ q) p = P (dirDeriv v q p) :=
    traceLift_dirDeriv_comp_clm L v (hq.differentiableAt (by norm_num))
  have h₂ (v w : Point n) : dirDeriv v (dirDeriv w (P ∘ q)) p =
      P (dirDeriv v (dirDeriv w q) p) := traceLift_dirDeriv_dirDeriv_comp_clm L v w hq
  cases term <;> simp only [superlinearRealPointSpectralTerm, Function.comp_apply, h₁, h₂, hP, hΛ]

/-- Zero padding and restriction give the real weighted estimate on any
embedded angular index, with the same bound and coordinatewise traces. -/
theorem exists_superlinear_weighted_indexed_spectral_estimate (k n : ℕ) {α : ℝ≥0}
    (hα₀ : 0 < α) (hα₁ : α < 1) {γ gap : ℝ} (hαγ : (α : ℝ) < γ)
    (hgap : gap = γ * (γ + k)) :
    ∃ C : ℝ≥0, ∀ (I : Type*) (e : I ↪ ℕ) (eigen : I → ℝ) (heigen : ∀ i, gap ≤ eigen i)
      {q Aq f : Point n → lp (fun _ : I => ℝ) 2} {Manchor Mbound : ℝ≥0},
      ContDiffOn ℝ 2 q (cylinder n 1) →
      (∀ p ∈ cylinder n 1, ‖q p‖ ≤ (Mbound : ℝ)) →
      (∀ p ∈ cylinder n 1, p.1 * ‖q p‖ ≤ (Manchor : ℝ)) →
      cylHolder α 1 f < ⊤ →
      (∀ p ∈ cylinder n 1, ∀ i, Aq p i = eigen i * q p i) →
      (∀ p ∈ cylinder n 1, normalizedSuperlinearBase k q p = f p + Aq p) →
      let M := (cylHolder α 1 f).toNNReal + Manchor
      ∃ G : Vec n → lp (fun _ : I => ℝ) 2,
        (∀ y ∈ ball (0 : Vec n) 1, has_spine_value 1 f y (G y)) ∧
        ∀ j : SuperlinearSpineComponent n, ∃ (H : Point n → lp (fun _ : I => ℝ) 2)
            (T : Vec n → lp (fun _ : I => ℝ) 2),
          (∀ p ∈ cylinder n (1 / 2), ∀ i, H p i = superlinearRealPointSpectralTerm j.term eigen q p i) ∧
          (∀ p ∈ cylinder n (1 / 2), ‖H p‖ ≤ (↑(C * M) : ℝ)) ∧
          (∀ p ∈ cylinder n (1 / 2), ∀ z ∈ cylinder n (1 / 2),
            ‖H p - H z‖ ≤ (↑(C * M) : ℝ) * jointDist p z ^ (α : ℝ)) ∧
          (∀ y ∈ ball (0 : Vec n) (1 / 2), has_spine_value (1 / 2) H y (T y)) ∧
          (∀ y i, T y i = superlinearRealSpineCoefficient eigen G j y i) := by
  obtain ⟨C, hC⟩ := exists_superlinear_weighted_real_spectral_estimate k n hα₀ hα₁ hαγ hgap
  refine ⟨C, ?_⟩
  intro I e eigen heigen q Aq f Ma Mb hq hsize hanchor hf hgraph heq M
  obtain ⟨Λ, P, _, hΛ, hΛon, _, hP, _, _, _, hdiag⟩ :=
    exists_realAngularDiagonalTransport e eigen gap heigen
  obtain ⟨R, hR, hRnorm⟩ := exists_realAngularRestrict e
  let L := P.toContinuousLinearMap
  have hRP (x : lp (fun _ : I => ℝ) 2) : R (P x) = x := by
    apply lp.ext
    funext i
    rw [hR, hP]
  have hopen : IsOpen (cylinder n 1) := isOpen_Ioo.prod isOpen_ball
  have hfEq : cylHolder α 1 (P ∘ f) = cylHolder α 1 f := by
    simp only [cylHolder, cylSup, Function.comp_apply, ← map_sub, LinearIsometry.norm_map]
  have hpde (p : Point n) (hp : p ∈ cylinder n 1) :
      normalizedSuperlinearBase k (P ∘ q) p = P (f p) + P (Aq p) := by
    change normalizedSuperlinearBase k (L ∘ q) p = L (f p) + L (Aq p)
    rw [normalizedSuperlinearBase_comp_clm L k (hq.contDiffAt (hopen.mem_nhds hp)),
      heq p hp, map_add]
  obtain ⟨G, hG, hrows⟩ := hC Λ hΛ (q := P ∘ q) (Aq := P ∘ Aq) (f := P ∘ f)
    (Manchor := Ma) (Mbound := Mb) (L.contDiff.comp_contDiffOn hq)
    (fun p hp => by simpa only [Function.comp_apply, LinearIsometry.norm_map] using hsize p hp)
    (fun p hp => by simpa only [Function.comp_apply, LinearIsometry.norm_map] using hanchor p hp)
    (by rwa [hfEq]) (fun p hp => hdiag (q p) (Aq p) (hgraph p hp)) hpde
  simp only [hfEq] at hrows
  refine ⟨R ∘ G, ?_, ?_⟩
  · intro y hy
    have h := R.continuous.continuousAt.tendsto.comp (hG y hy)
    simpa only [has_spine_value, Function.comp_def, hRP] using h
  · intro j
    obtain ⟨H, hcoeff, hsize, hinc, _, htrace⟩ := hrows j
    let gap_pos : 0 < gap := hgap.symm ▸ mul_pos (α.coe_nonneg.trans_lt hαγ)
      (add_pos_of_pos_of_nonneg (α.coe_nonneg.trans_lt hαγ) (Nat.cast_nonneg k))
    let T := superlinearRealSpectralSpineValue gap_pos Λ hΛ G j
    have hcontract (x : RealAngularModes) : ‖R x‖ ≤ ‖x‖ := by
      simpa only [one_mul] using R.le_of_opNorm_le hRnorm x
    refine ⟨R ∘ H, R ∘ T, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp i
      have hp₁ : p ∈ cylinder n 1 :=
        ⟨⟨hp.1.1, hp.1.2.trans (by norm_num)⟩, ball_subset_ball (by norm_num) hp.2⟩
      rw [Function.comp_apply, hR, hcoeff p hp (e i)]
      exact superlinearRealPointSpectralTerm_pad e P hP eigen Λ hΛon _
        (hq.contDiffAt (hopen.mem_nhds hp₁)) i
    · intro p hp
      exact (hcontract (H p)).trans (hsize p hp)
    · intro p hp z hz
      simp only [Function.comp_apply, ← map_sub]
      exact (hcontract (H p - H z)).trans (hinc p hp z hz)
    · intro y hy
      exact R.continuous.continuousAt.tendsto.comp (htrace y hy)
    · intro y i
      rw [Function.comp_apply, hR]
      change superlinearRealSpectralSpineValue gap_pos Λ hΛ G j y (e i) = _
      rw [superlinearRealSpectralSpineValue_apply]
      cases j <;> simp only [superlinearRealSpineCoefficient, Function.comp_apply, hR, hΛon]

end Schauder
