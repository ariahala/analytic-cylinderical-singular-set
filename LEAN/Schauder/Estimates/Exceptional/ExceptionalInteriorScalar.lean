import Schauder.Estimates.Exceptional.ExceptionalInteriorEstimate

/-! The real scalar interior estimate for an exceptional mode. -/

namespace Schauder

open Filter Metric Set
open scoped ContDiff Laplacian NNReal Topology

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private def scalarToMode : ℝ →L[ℝ] AngularModes 1 :=
  (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℂ)).symm.toContinuousLinearMap.comp
    Complex.ofRealCLM

private def modeToScalar : AngularModes 1 →L[ℝ] ℝ :=
  Complex.reCLM.comp (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℂ)).toContinuousLinearMap

private theorem modeToScalar_scalarToMode (x : ℝ) :
    modeToScalar (scalarToMode x) = x := by
  change ((PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℂ))
    ((PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℂ)).symm (x : ℂ))).re = x
  rw [ContinuousLinearEquiv.apply_symm_apply, Complex.ofReal_re]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem scalarToMode_fderiv {u : V → ℝ} {x : V} (h : DifferentiableAt ℝ u x) (d : V) :
    fderiv ℝ (scalarToMode ∘ u) x d = scalarToMode (fderiv ℝ u x d) := by
  rw [(scalarToMode.hasFDerivAt.comp x h.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem scalarToMode_fderiv_fderiv {u : V → ℝ} {x : V}
    (h : ContDiffAt ℝ 2 u x) (d w : V) :
    fderiv ℝ (fun y => fderiv ℝ (scalarToMode ∘ u) y w) x d =
      scalarToMode (fderiv ℝ (fun y => fderiv ℝ u y w) x d) := by
  have hnear : (fun y => fderiv ℝ (scalarToMode ∘ u) y w) =ᶠ[𝓝 x]
      (scalarToMode ∘ fun y => fderiv ℝ u y w) :=
    (h.eventually (by norm_num)).mono fun y hy =>
      scalarToMode_fderiv (hy.differentiableAt (by norm_num)) w
  rw [hnear.fderiv_eq]
  exact scalarToMode_fderiv
    (((h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)) d

/-- On concentric nested balls, a real scalar equation with Hölder drift
and zeroth-order coefficient gives uniform estimates for the value and
the first and second directional derivatives in the given basis. -/
theorem exists_exceptional_scalar_interior_estimate {ι : Type*} [Fintype ι]
    (φ : ContDiffBump (0 : V)) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (e : OrthonormalBasis ι ℝ V) (i₀ : ι) (B E : ℝ≥0) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) :
    ∃ C : ℝ≥0, ∀ (z : V) {u g : V → ℝ} {b v : V → ℝ} {M G : ℝ≥0},
      HolderBoundOn α (ball z R) b B → HolderBoundOn α (ball z R) v E →
      ContDiffOn ℝ 2 u (ball z R) →
      (∀ x ∈ ball z R, ‖u x‖ ≤ M) → HolderBoundOn α (ball z R) g G →
      (∀ x ∈ ball z R, Δ u x + b x * fderiv ℝ u x (e i₀) + v x * u x = g x) →
      HolderBoundOn α (ball z r) u (C * (M + G)) ∧
        (∀ i, HolderBoundOn α (ball z r) (fun x => fderiv ℝ u x (e i)) (C * (M + G))) ∧
        (∀ i j, HolderBoundOn α (ball z r)
          (fun x => fderiv ℝ (fun y => fderiv ℝ u y (e j)) x (e i)) (C * (M + G))) := by
  let terms : Option (ι ⊕ (ι × ι)) → SuperlinearResolventTerm V
    | none => .value
    | some (.inl i) => .deriv (e i)
    | some (.inr (i, j)) => .second (e i) (e j)
  obtain ⟨C, hC⟩ := exists_exceptional_interior_estimate φ hα₀ hα₁ e i₀ terms B E hr hrR
  let K := ‖modeToScalar‖₊ * C * ‖scalarToMode‖₊
  refine ⟨K, ?_⟩
  intro z u g b v M G hb hv hu hM hG heq
  have hu' (x : V) (hx : x ∈ ball z R) : ContDiffAt ℝ 2 u x :=
    hu.contDiffAt (isOpen_ball.mem_nhds hx)
  have huL : ContDiffOn ℝ 2 (scalarToMode ∘ u) (ball z R) :=
    scalarToMode.contDiff.comp_contDiffOn hu
  have hML (x : V) (hx : x ∈ ball z R) : ‖(scalarToMode ∘ u) x‖ ≤ ↑(‖scalarToMode‖₊ * M) := by
    rw [NNReal.coe_mul, coe_nnNorm]
    exact (scalarToMode.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hM x hx) (norm_nonneg _))
  have heqL (x : V) (hx : x ∈ ball z R) :
      Δ (scalarToMode ∘ u) x + b x • fderiv ℝ (scalarToMode ∘ u) x (e i₀) +
        v x • (scalarToMode ∘ u) x = (scalarToMode ∘ g) x := by
    rw [(hu' x hx).laplacian_CLM_comp_left, scalarToMode_fderiv
      ((hu' x hx).differentiableAt (by norm_num))]
    change scalarToMode (Δ u x) + b x • scalarToMode (fderiv ℝ u x (e i₀)) +
      v x • scalarToMode (u x) = scalarToMode (g x)
    have h : Δ u x + b x • fderiv ℝ u x (e i₀) + v x • u x = g x := heq x hx
    simpa only [map_add, map_smul] using congrArg scalarToMode h
  have hest := hC z hb hv huL hML (hG.clm scalarToMode) heqL
  have hrec j : HolderBoundOn α (ball z r)
      (fun x => modeToScalar (superlinearFrozenTerm (terms j) (fun _ => 0) (scalarToMode ∘ u) x))
      (K * (M + G)) := by
    have h := (hest j).clm modeToScalar
    exact h.mono (le_of_eq (by dsimp [K]; ring))
  refine ⟨(hrec none).congr (fun x _ => modeToScalar_scalarToMode (u x)), ?_, ?_⟩
  · intro i
    refine (hrec (some (.inl i))).congr fun x hx => ?_
    change modeToScalar (fderiv ℝ (scalarToMode ∘ u) x (e i)) = _
    rw [scalarToMode_fderiv ((hu' x (ball_subset_ball hrR.le hx)).differentiableAt (by norm_num)),
      modeToScalar_scalarToMode]
  · intro i j
    refine (hrec (some (.inr (i, j)))).congr fun x hx => ?_
    change modeToScalar (fderiv ℝ (fun y => fderiv ℝ (scalarToMode ∘ u) y (e j)) x (e i)) = _
    rw [scalarToMode_fderiv_fderiv (hu' x (ball_subset_ball hrR.le hx)), modeToScalar_scalarToMode]

end

end Schauder
