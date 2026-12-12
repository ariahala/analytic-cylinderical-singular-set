import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationTest

/-! # Finite base Taylor polynomials for weak translation trials -/

namespace Schauder.Analyticity
open Filter Set
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Monomials of degree at most two in the radial and axial coordinates. -/
abbrev SimonBaseTaylorIndex (n : ℕ) := Unit ⊕ (Fin (n+1) ⊕ Fin (n+1) × Fin (n+1))

def simonBaseTaylorMonomial (p : Point n) : SimonBaseTaylorIndex n → Point n → ℝ :=
  Sum.elim (fun _ _ => 1) (Sum.elim
    (fun j y => simonBaseCoordinate n j (y-p))
    (fun ij y => (2:ℝ)⁻¹ * (simonBaseCoordinate n ij.1 (y-p) * simonBaseCoordinate n ij.2 (y-p))))

theorem contDiff_simonBaseTaylorMonomial (p : Point n) (i : SimonBaseTaylorIndex n) :
    ContDiff ℝ ∞ (simonBaseTaylorMonomial p i) := by
  rcases i with _ | (j | ij)
  · exact contDiff_const
  · exact (simonBaseCoordinate n j).contDiff.comp (contDiff_id.sub contDiff_const)
  · exact contDiff_const.mul (((simonBaseCoordinate n ij.1).contDiff.comp
      (contDiff_id.sub contDiff_const)).mul ((simonBaseCoordinate n ij.2).contDiff.comp
      (contDiff_id.sub contDiff_const)))

/-- Value, differential and second differential in the coordinate frame. -/
def simonBaseTaylorCoefficients (f : Point n → E) (p : Point n) : SimonBaseTaylorIndex n → E :=
  Sum.elim (fun _ => f p) (Sum.elim (fun j => dirDeriv (coordDir n j) f p)
    (fun ij => fderiv ℝ (fderiv ℝ f) p (coordDir n ij.1) (coordDir n ij.2)))

/-- Finite sums of smooth amplitudes with fixed vector-valued coefficients. -/
def simonBaseTaylorSum (p : Point n) (c : SimonBaseTaylorIndex n → E) (y : Point n) : E :=
  ∑ i, simonBaseTaylorMonomial p i y • c i

theorem contDiff_simonBaseTaylorSum (p : Point n) (c : SimonBaseTaylorIndex n → E) :
    ContDiff ℝ ∞ (simonBaseTaylorSum p c) :=
  ContDiff.sum fun i _ => (contDiff_simonBaseTaylorMonomial p i).smul contDiff_const

/-- The directional second derivative and the continuous bilinear second differential agree. -/
theorem simonBaseTaylor_second {f : Point n → E} {p : Point n} (hf : ContDiffAt ℝ 2 f p)
    (v w : Point n) : dirDeriv v (dirDeriv w f) p = fderiv ℝ (fderiv ℝ f) p v w := by
  let S := ContinuousLinearMap.apply ℝ E w
  have h := S.hasFDerivAt.comp p ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  exact congrArg (fun L : Point n →L[ℝ] E => L v) h.fderiv

private theorem simonBaseTaylorSum_eq (f : Point n → E) (p y : Point n) :
    simonBaseTaylorSum p (simonBaseTaylorCoefficients f p) y =
      f p + fderiv ℝ f p (y-p) + (2:ℝ)⁻¹ • fderiv ℝ (fderiv ℝ f) p (y-p) (y-p) := by
  let D := fderiv ℝ f p
  let H := fderiv ℝ (fderiv ℝ f) p
  let x := y - p
  let a (i : Fin (n+1)) := simonBaseCoordinate n i x
  have he : ∑ i, a i • coordDir n i = x := sum_simonBaseCoordinate_smul_coordDir x
  have hd : D x = ∑ i, a i • D (coordDir n i) := by
    conv_lhs => rw [← he]
    simp only [map_sum,map_smul]
  have hh : H x x = ∑ i, ∑ j, (a i * a j) • H (coordDir n i) (coordDir n j) := by
    conv_lhs => rw [← he]
    simp only [map_sum,map_smul,sum_apply,smul_apply,
      Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  change _ = f p + D x + (2:ℝ)⁻¹ • H x x
  rw [hd,hh]
  simp only [simonBaseTaylorSum,Fintype.sum_sum_type,Fintype.sum_prod_type,simonBaseTaylorCoefficients,
    simonBaseTaylorMonomial,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,
    Fintype.card_unit,one_smul,Finset.smul_sum,smul_smul,add_assoc]
  rfl

/-- At the expansion point the polynomial has exactly the same two-jet as
the original twice continuously differentiable function. -/
theorem simonBaseTaylorSum_twoJet {f : Point n → E} {p : Point n} (hf : ContDiffAt ℝ 2 f p) :
    let T := simonBaseTaylorSum p (simonBaseTaylorCoefficients f p)
    T p = f p ∧ fderiv ℝ T p = fderiv ℝ f p ∧ ∀ v w,
      dirDeriv v (dirDeriv w T) p = dirDeriv v (dirDeriv w f) p := by
  intro T
  let D := fderiv ℝ f p
  let H := fderiv ℝ (fderiv ℝ f) p
  let X (y : Point n) := y - p
  have hX (y) : HasFDerivAt X (ContinuousLinearMap.id ℝ (Point n)) y :=
    (hasFDerivAt_id y).sub_const p
  have hT (y : Point n) : HasFDerivAt T
      (D + (2:ℝ)⁻¹ • (H.flip (X y) + H (X y))) y := by
    have hB := H.hasFDerivAt_of_bilinear (hX y) (hX y)
    have h := (((D.hasFDerivAt.comp y (hX y)).const_add (f p)).add (hB.const_smul (2:ℝ)⁻¹))
    apply (h.congr_fderiv ?_).congr_of_eventuallyEq
    · exact Filter.Eventually.of_forall (simonBaseTaylorSum_eq f p)
    · apply ContinuousLinearMap.ext
      intro v
      change D v + (2:ℝ)⁻¹ • (H (X y) v + H v (X y)) = D v + (2:ℝ)⁻¹ • (H v (X y) + H (X y) v)
      rw [add_comm (H (X y) v) (H v (X y))]
  refine ⟨by simp [T,simonBaseTaylorSum_eq],by simpa [X] using (hT p).fderiv,?_⟩
  intro v w
  have he : dirDeriv w T = fun y => D w + (2:ℝ)⁻¹ • ((H.flip w + H w) (X y)) := by
    funext y
    simp only [dirDeriv,(hT y).fderiv,add_apply,smul_apply,
      ContinuousLinearMap.flip_apply,add_comm]
  rw [he,simonBaseTaylor_second hf]
  have h := (((H.flip w + H w).hasFDerivAt.comp p (hX p)).const_smul (2:ℝ)⁻¹).const_add (D w)
  change fderiv ℝ _ p v = H v w
  refine (congrArg (fun L : Point n →L[ℝ] E => L v) h.fderiv).trans ?_
  have hsym : H w v = H v w := hf.isSymmSndFDerivAt (by norm_num) w v
  simp only [smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    add_apply,ContinuousLinearMap.flip_apply,hsym,← two_smul ℝ,smul_smul]
  norm_num

/-- At a fixed point every direction of the finite Taylor sum and of its
first and second derivatives depends continuously on the coefficient vector. -/
theorem continuous_simonBaseTaylorSum_twoJet (p : Point n) (v w : Point n) :
    Continuous (fun c : SimonBaseTaylorIndex n → E => simonBaseTaylorSum p c p) ∧
    Continuous (fun c : SimonBaseTaylorIndex n → E => dirDeriv v (simonBaseTaylorSum p c) p) ∧
    Continuous (fun c : SimonBaseTaylorIndex n → E => dirDeriv v (dirDeriv w (simonBaseTaylorSum p c)) p) := by
  let C := SimonBaseTaylorIndex n → E
  let Φ (y : Point n) : C →L[ℝ] E := ∑ i, simonBaseTaylorMonomial p i y • ContinuousLinearMap.proj i
  have hΦ : ContDiff ℝ ∞ Φ :=
    ContDiff.sum fun i _ => (contDiff_simonBaseTaylorMonomial p i).smul contDiff_const
  have he c : simonBaseTaylorSum p c = fun y => Φ y c := by
    funext y
    simp only [simonBaseTaylorSum,Φ,sum_apply,smul_apply]
    rfl
  have hD (c : C) (u y : Point n) : dirDeriv u (simonBaseTaylorSum p c) y = (dirDeriv u Φ y) c := by
    rw [he]
    let ev := ContinuousLinearMap.apply ℝ E c
    exact congrArg (fun L : Point n →L[ℝ] E => L u)
      (ev.hasFDerivAt.comp y (hΦ.differentiable (by simp) y).hasFDerivAt).fderiv
  refine ⟨(Φ p).continuous.congr fun c => congrFun (he c).symm p,
    (dirDeriv v Φ p).continuous.congr fun c => (hD c v p).symm,?_⟩
  apply (dirDeriv v (dirDeriv w Φ) p).continuous.congr
  intro c
  rw [show dirDeriv w (simonBaseTaylorSum p c) = fun y => (dirDeriv w Φ y) c from funext (hD c w)]
  let ev := ContinuousLinearMap.apply ℝ E c
  let ev' := ContinuousLinearMap.apply ℝ (C →L[ℝ] E) w
  have hφ : DifferentiableAt ℝ (dirDeriv w Φ) p := by
    change DifferentiableAt ℝ (ev' ∘ fderiv ℝ Φ) p
    exact ev'.differentiableAt.comp p ((hΦ.contDiffAt.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero)
  exact (congrArg (fun L : Point n →L[ℝ] E => L v) (ev.hasFDerivAt.comp p hφ.hasFDerivAt).fderiv).symm

variable {k : ℕ}

private theorem taylorSum_cylinder_jets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point n → E} {p : Point n} (hf : ContDiffAt ℝ 2 f p) :
    let T := simonBaseTaylorSum p (simonBaseTaylorCoefficients f p)
    T p = f p ∧ cylGradient T p = cylGradient f p ∧ weightedHessian T p = weightedHessian f p ∧
      translationOp k T p = translationOp k f p := by
  intro T
  obtain ⟨hv,hd,hh⟩ := simonBaseTaylorSum_twoJet hf
  have hd' (v) : dirDeriv v T p = dirDeriv v f p :=
    congrArg (fun L : Point n →L[ℝ] E => L v) hd
  refine ⟨hv,PiLp.ext (fun a => hd' _), PiLp.ext (fun a => PiLp.ext (fun b =>
    congrArg (p.1 • ·) (hh _ _))),?_⟩
  change ∀ v w, dirDeriv v (dirDeriv w T) p = dirDeriv v (dirDeriv w f) p at hh
  simp only [translationOp,hh,hd']

private theorem cubeJet_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Point n → E} {p : Point n} (h : f =ᶠ[𝓝 p] g) :
    f p = g p ∧ cylGradient f p = cylGradient g p ∧ weightedHessian f p = weightedHessian g p := by
  refine ⟨h.eq_of_nhds,PiLp.ext (fun a => congrArg (fun L : Point n →L[ℝ] E => L (coordDir n a)) h.fderiv_eq),
    PiLp.ext (fun a => PiLp.ext (fun b => congrArg (p.1 • ·) ?_))⟩
  have hd : dirDeriv (coordDir n b) f =ᶠ[𝓝 p] dirDeriv (coordDir n b) g :=
    h.fderiv.mono fun _ hx => congrArg (fun L : Point n →L[ℝ] E => L (coordDir n b)) hx
  exact congrArg (fun L : Point n →L[ℝ] E => L (coordDir n a)) hd.fderiv_eq

private theorem continuous_weightedTaylorHeight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Point n) :
    Continuous (fun c : SimonBaseTaylorIndex n → E => weightedHessian (simonBaseTaylorSum p c) p) ∧
    Continuous (fun c : SimonBaseTaylorIndex n → E => cylGradient (simonBaseTaylorSum p c) p) := by
  constructor
  · apply (PiLp.continuous_toLp 2 (fun _ : Fin (n+1) => PiLp 2 (fun _ : Fin (n+1) => E))).comp
    apply continuous_pi
    intro a
    apply (PiLp.continuous_toLp 2 (fun _ : Fin (n+1) => E)).comp
    apply continuous_pi
    intro b
    exact ((continuous_simonBaseTaylorSum_twoJet p (coordDir n a) (coordDir n b)).2.2).const_smul p.1
  · apply (PiLp.continuous_toLp 2 (fun _ : Fin (n+1) => E)).comp
    apply continuous_pi
    intro a
    exact (continuous_simonBaseTaylorSum_twoJet p (coordDir n a) (coordDir n a)).2.1


end
end Schauder.Analyticity
