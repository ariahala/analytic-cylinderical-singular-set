import Schauder.Estimates.Exceptional.ExceptionalLiouvilleFrequency
import Schauder.Estimates.Exceptional.ExceptionalLiouvilleLogRadius
import Schauder.Estimates.Exceptional.ExceptionalLiouvilleStripJets

/-! The exceptional Liouville lemma on the full positive half-cylinder. -/

namespace Schauder

open Set
open scoped Laplacian NNReal

/-- A strip-bounded (C^2) solution of the homogeneous exceptional scalar equation
vanishes on the positive half-cylinder. Only positive radii enter the hypotheses. -/
theorem exceptional_liouville_of_strip_bounded {n k : ℕ} (hk : 0 < k) {c : ℝ} (hc : 0 < c)
    {u : Point n → ℝ} (hu : ContDiffOn ℝ 2 u (Ioi 0 ×ˢ univ))
    (heq : ∀ r > 0, ∀ y : Vec n, normalizedSuperlinearBase k u (r, y) + c * u (r, y) = 0)
    (hb : ∀ R > 0, ∃ M : ℝ≥0, ∀ r, 0 < r → r < R → ∀ y : Vec n, ‖u (r, y)‖ ≤ M) :
    ∀ r > 0, ∀ y : Vec n, u (r, y) = 0 := by
  let Ω : Set (Point n) := Ioi 0 ×ˢ univ
  let A (p : Point n) : Point n := (Real.exp p.1, p.2)
  let W (p : Point n) : ℝ := u (A p)
  let V (p : Point n) : ℝ := Real.exp p.1 * dirDeriv (radialDir n) u (A p)
  let H (p : Point n) : ℝ := V p + Real.exp p.1 ^ 2 *
    dirDeriv (radialDir n) (dirDeriv (radialDir n) u) (A p)
  let Wc : Point n → ℂ := Complex.ofRealCLM ∘ W
  let Vc : Point n → ℂ := Complex.ofRealCLM ∘ V
  let Hc : Point n → ℂ := Complex.ofRealCLM ∘ H
  have hΩ : IsOpen Ω := isOpen_Ioi.prod isOpen_univ
  have hA : ContDiff ℝ 2 A := (Real.contDiff_exp.comp contDiff_fst).prodMk contDiff_snd
  have hmap : MapsTo A univ Ω := fun p _ ↦ ⟨Real.exp_pos p.1, mem_univ _⟩
  have hW : ContDiff ℝ 2 W := contDiffOn_univ.mp (hu.comp hA.contDiffOn hmap)
  have hD (d : Point n) : ContDiffOn ℝ 1 (dirDeriv d u) Ω :=
    (hu.fderiv_of_isOpen hΩ (by norm_num)).clm_apply contDiffOn_const
  have hDc (d : Point n) : Continuous (fun p ↦ dirDeriv d u (A p)) :=
    continuousOn_univ.mp ((hD d).continuousOn.comp hA.continuous.continuousOn hmap)
  have hDDc (d w : Point n) : Continuous (fun p ↦ dirDeriv d (dirDeriv w u) (A p)) := by
    have h₀ : ContDiffOn ℝ 0 (dirDeriv d (dirDeriv w u)) Ω :=
      ((hD w).fderiv_of_isOpen hΩ (by norm_num)).clm_apply contDiffOn_const
    exact continuousOn_univ.mp (h₀.continuousOn.comp hA.continuous.continuousOn hmap)
  have hV : Continuous V := (Real.continuous_exp.comp continuous_fst).mul (hDc _)
  have hH : Continuous H :=
    hV.add (((Real.continuous_exp.comp continuous_fst).pow 2).mul (hDDc _ _))
  have hfirst (t : ℝ) (y : Vec n) : HasDerivAt (fun s ↦ W (s, y)) (V (t, y)) t :=
    (exceptional_logRadius_equation hu heq t y).1
  have htimes (t : ℝ) (y : Vec n) : HasDerivAt (fun s ↦ V (s, y)) (H (t, y)) t := by
    let p : Point n := (Real.exp t, y)
    have hp : p ∈ Ω := ⟨Real.exp_pos t, mem_univ _⟩
    have hAt := ((hD (radialDir n)).contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by norm_num)
    have ha : HasDerivAt (fun s : ℝ ↦ (Real.exp s, y))
        (Real.exp t • radialDir n) t := by
      simpa [radialDir] using (Real.hasDerivAt_exp t).prodMk (hasDerivAt_const t y)
    simpa only [V, H, A, p, Function.comp_def, Pi.mul_def, map_smul, smul_eq_mul, dirDeriv,
      pow_two, mul_assoc]
      using (Real.hasDerivAt_exp t).mul (hAt.hasFDerivAt.comp_hasDerivAt t ha)
  have heqH (t : ℝ) (y : Vec n) :
      H (t, y) = -c * W (t, y) - (k : ℝ) * V (t, y) -
        Real.exp (2 * t) * (Δ (fun z : Vec n ↦ W (t, z))) y :=
    (htimes t y).unique (exceptional_logRadius_equation hu heq t y).2
  obtain ⟨C, hjet⟩ := exists_exceptional_strip_jet_bound n k c
  have hStrip (T : ℝ) : ∃ B : ℝ, ∀ t ≤ T, ∀ y : Vec n,
      ‖Wc (t, y)‖ ≤ B ∧ ‖Vc (t, y)‖ ≤ B ∧ ‖Hc (t, y)‖ ≤ B := by
    let R := Real.exp T
    obtain ⟨M, hM⟩ := hb (2 * R) (by dsimp [R]; positivity)
    refine ⟨M + 2 * ((C : ℝ) * M), fun t ht y ↦ ?_⟩
    have hr := Real.exp_pos t
    have hrR : Real.exp t ≤ R := Real.exp_le_exp.mpr ht
    have hr2 : Real.exp t < 2 * R := hrR.trans_lt (by
      dsimp [R]
      linarith only [Real.exp_pos T])
    obtain ⟨hJ₁, hJ₂⟩ := hjet hu heq hM (Real.exp t) hr hrR y
    have hV₀ : ‖V (t, y)‖ ≤ (C : ℝ) * M := by
      simpa only [V, A, coordDir, Fin.cases_zero, NNReal.coe_mul] using hJ₁ (0 : Fin (n + 1))
    have hH₀ : ‖H (t, y)‖ ≤ 2 * ((C : ℝ) * M) := by
      refine (norm_add_le _ _).trans ?_
      rw [two_mul]
      refine add_le_add hV₀ ?_
      simpa only [A, coordDir, Fin.cases_zero, NNReal.coe_mul] using
        hJ₂ (0 : Fin (n + 1)) (0 : Fin (n + 1))
    simp only [Wc, Vc, Hc, Function.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real]
    refine ⟨(hM (Real.exp t) hr hr2 y).trans (le_add_of_nonneg_right (by positivity)),
      hV₀.trans ?_, hH₀.trans ?_⟩
    · nlinarith only [C.coe_nonneg, M.coe_nonneg, mul_nonneg C.coe_nonneg M.coe_nonneg]
    · linarith only [M.coe_nonneg]
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hSpace (t : ℝ) : ContDiff ℝ 2 (fun y : Vec n ↦ W (t, y)) :=
    hW.comp (contDiff_const.prodMk contDiff_id)
  have hSpacec (t : ℝ) : ContDiff ℝ 2 (fun y : Vec n ↦ Wc (t, y)) :=
    Complex.ofRealCLM.contDiff.comp (hSpace t)
  have hcD {g : Vec n → ℝ} {y : Vec n} (hg : DifferentiableAt ℝ g y) (d : Vec n) :
      fderiv ℝ (Complex.ofRealCLM ∘ g) y d = Complex.ofRealCLM (fderiv ℝ g y d) := by
    rw [(Complex.ofRealCLM.hasFDerivAt.comp y hg.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply]
  have hSpaceBd (t : ℝ) : ∃ B₁ B₂ : ℝ,
      let g := fun y ↦ Wc (t, y)
      (∀ i y, ‖fderiv ℝ g y (b i)‖ ≤ B₁) ∧
      (∀ i y, ‖fderiv ℝ (fun z ↦ fderiv ℝ g z (b i)) y (b i)‖ ≤ B₂) := by
    let r := Real.exp t
    have hr : 0 < r := Real.exp_pos t
    obtain ⟨M, hM⟩ := hb (2 * r) (by positivity)
    have hD₀ (i : Fin n) : (fun z ↦ fderiv ℝ (fun y ↦ Wc (t, y)) z (b i)) =
        Complex.ofRealCLM ∘ (fun z ↦ fderiv ℝ (fun y ↦ W (t, y)) z (b i)) :=
      funext fun z ↦ hcD ((hSpace t).differentiable (by norm_num) z) (b i)
    refine ⟨(C : ℝ) * M / r, (C : ℝ) * M / r ^ 2, ?_, ?_⟩
    · intro i y
      rw [congrFun (hD₀ i) y, Function.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real]
      change ‖fderiv ℝ (fun z : Vec n ↦ u (r, z)) y (b i)‖ ≤ _
      rw [(exceptional_tangential_slice_jets_eq hu hr y i).1, le_div_iff₀ hr, mul_comm]
      have h := (hjet hu heq hM r hr le_rfl y).1 i.succ
      rw [norm_mul, Real.norm_of_nonneg hr.le] at h
      exact h
    · intro i y
      rw [hD₀, hcD (((hSpace t).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
        |>.differentiable (by norm_num) y), Complex.ofRealCLM_apply, Complex.norm_real]
      change ‖fderiv ℝ (fun z : Vec n ↦ fderiv ℝ (fun w : Vec n ↦ u (r, w)) z (b i)) y (b i)‖ ≤ _
      rw [(exceptional_tangential_slice_jets_eq hu hr y i).2, le_div_iff₀ (pow_pos hr 2),
        mul_comm]
      have h := (hjet hu heq hM r hr le_rfl y).2 i.succ i.succ
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg r)] at h
      exact h
  have hComplexEq (t : ℝ) (y : Vec n) :
      Hc (t, y) = (-c) • Wc (t, y) - (k : ℝ) • Vc (t, y) -
        Real.exp (2 * t) • (Δ (fun z ↦ Wc (t, z))) y := by
    have h := congrArg Complex.ofRealCLM (heqH t y)
    rw [show (fun z ↦ Wc (t, z)) = Complex.ofRealCLM ∘ (fun z ↦ W (t, z)) from rfl,
      (hSpace t).contDiffAt.laplacian_CLM_comp_left]
    simpa only [Wc, Vc, Hc, Function.comp_apply, ← smul_eq_mul, map_sub, map_smul] using h
  have hz := exceptional_log_equation_eq_zero b (by exact_mod_cast hk : 0 < (k : ℝ)) hc
    (Complex.ofRealCLM.continuous.comp hW.continuous) (Complex.ofRealCLM.continuous.comp hV)
    (Complex.ofRealCLM.continuous.comp hH) hStrip
    (fun t y ↦ Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hfirst t y))
    (fun t y ↦ Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (htimes t y))
    hSpacec hSpaceBd hComplexEq
  intro r hr y
  simpa only [Wc, W, A, Function.comp_apply, Complex.ofRealCLM_apply, Real.exp_log hr, Complex.ofReal_eq_zero]
    using hz (Real.log r) y

end Schauder
