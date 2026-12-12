import Schauder.Estimates.Exceptional.ExceptionalAnnularEstimate
import Schauder.Estimates.Superlinear.Interior.SuperlinearBaseChart

/-! Uniform weighted jet bounds on positive strips, with unrestricted tangential coordinate. -/

namespace Schauder

open Set Metric
open scoped NNReal Laplacian

/-- Rescale each ball by its center radius to estimate the weighted jets of a
homogeneous exceptional solution from its size on a larger strip. -/
theorem exists_exceptional_strip_jet_bound (n k : ℕ) (c : ℝ) :
    ∃ C : ℝ≥0, ∀ {u : Point n → ℝ} {R : ℝ} {M : ℝ≥0},
      ContDiffOn ℝ 2 u (Ioi 0 ×ˢ univ) →
      (∀ r > 0, ∀ y : Vec n, normalizedSuperlinearBase k u (r, y) + c * u (r, y) = 0) →
      (∀ r, 0 < r → r < 2 * R → ∀ y : Vec n, ‖u (r, y)‖ ≤ M) →
      ∀ r, 0 < r → r ≤ R → ∀ y : Vec n,
        (∀ i, ‖r * dirDeriv (coordDir n i) u (r, y)‖ ≤ C * M) ∧
        (∀ i j, ‖r ^ 2 * dirDeriv (coordDir n i) (dirDeriv (coordDir n j) u) (r, y)‖ ≤ C * M) := by
  let V := SpineBase n
  let A := spineBaseChart n
  let e := spineBaseBasis n
  let φ : ContDiffBump (0 : V) := ⟨1, 2, by norm_num, by norm_num⟩
  obtain ⟨C, hC⟩ := exists_exceptional_annular_estimate φ k c
    (α := 1 / 2) (by norm_num) (by norm_num) e (.inl ())
  refine ⟨C, ?_⟩
  intro u R M hu heq hb r hr hrR y
  let p := A.symm (r, y)
  let q := u ∘ A
  let ρ := superlinearRadius (e (.inl ())) p
  have hρ : ρ = r := by
    change superlinearRadius (spineBaseRadial n) p = r
    rw [superlinearRadius_spineBase, show A p = (r, y) from A.apply_symm_apply _]
  have hρp : 0 < ρ := hρ ▸ hr
  let S := ball p (ρ / 8)
  have hA (x : V) : superlinearRadius (e (.inl ())) x = (A x).1 :=
    superlinearRadius_spineBase x
  have hS (x : V) (hx : x ∈ S) : 0 < (A x).1 ∧ (A x).1 < 2 * R := by
    have hclose : |(A x).1 - r| ≤ dist x p := by
      rw [← Real.norm_eq_abs, dist_eq_norm, ← show (A p).1 = r from
        congrArg Prod.fst (A.apply_symm_apply (r, y)), ← Prod.fst_sub, ← map_sub]
      exact WithLp.norm_fst_le ℝ (x - p)
    have hxp : dist x p < ρ / 8 := mem_ball.mp hx
    rw [hρ] at hxp
    obtain ⟨hlo, hhi⟩ := abs_le.mp hclose
    constructor <;> linarith only [hlo, hhi, hxp, hr, hrR]
  have hpos (x : V) (hx : x ∈ S) : A x ∈ Ioi 0 ×ˢ univ :=
    ⟨(hS x hx).1, mem_univ _⟩
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (Vec n))) := isOpen_Ioi.prod isOpen_univ
  have hqc : ContDiffOn ℝ 2 q S :=
    hu.comp A.toContinuousLinearMap.contDiff.contDiffOn hpos
  have hqb (x : V) (hx : x ∈ S) : ‖q x‖ ≤ M :=
    hb (A x).1 (hS x hx).1 (hS x hx).2 (A x).2
  have heq' (x : V) (hx : x ∈ S) :
      superlinearRadialOperator (k : ℝ) (e (.inl ())) q x + c * q x = 0 := by
    have hop := normalizedSuperlinearBase_spineBaseChart k u x
      (hu.contDiffAt (hopen.mem_nhds (hpos x hx)))
    change superlinearRadialOperator (k : ℝ) (e (.inl ())) q x =
      normalizedSuperlinearBase k u (A x) at hop
    rw [hop]
    exact heq (A x).1 (hS x hx).1 (A x).2
  have hForcing : HolderBoundOn (1 / 2) (ball (0 : V) (1 / 8))
      ((fun _ : V ↦ (0 : ℝ)) ∘ fun x ↦ p + ρ • x) 0 := by
    refine ⟨fun x hx ↦ by simp, HolderOnWith.of_dist_le ?_⟩
    intro a ha b hb
    simp
  obtain ⟨-, h1, h2⟩ := hC p hρp hqc hqb hForcing heq'
  let j : Fin (n + 1) → Unit ⊕ Fin n := Fin.cases (.inl ()) Sum.inr
  have hj (i : Fin (n + 1)) : A (e (j i)) = coordDir n i := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact spineBaseChart_basis_radial n
    · exact spineBaseChart_basis_tangent j
  have hp : p ∈ S := mem_ball_self (by positivity)
  have hqat : ContDiffAt ℝ 2 q p := hqc.contDiffAt (isOpen_ball.mem_nhds hp)
  have hzero : (0 : V) ∈ ball 0 (1 / 16 : ℝ) := mem_ball_self (by norm_num)
  have hpoint : A p = (r, y) := A.apply_symm_apply _
  have huat : ContDiffAt ℝ 2 u (A p) := hu.contDiffAt (hopen.mem_nhds (hpos p hp))
  constructor
  · intro i
    have h := (h1 (j i)).norm_le 0 hzero
    have hscale := fderiv_spine_rescale_apply (q := q) (p := p) (ρ := ρ) (x := 0)
      (by simpa only [smul_zero, add_zero] using hqat.differentiableAt (by norm_num)) (e (j i))
    rw [smul_zero, add_zero, hρ, smul_eq_mul] at hscale
    change ‖fderiv ℝ (fun x : V ↦ q (p + ρ • x)) 0 (e (j i))‖ ≤ _ at h
    rw [hρ] at h
    rw [hscale, (huat.differentiableAt (by norm_num)).hasFDerivAt.comp p
      A.toContinuousLinearMap.hasFDerivAt |>.fderiv, ContinuousLinearMap.comp_apply] at h
    change ‖r * fderiv ℝ u (A p) (A (e (j i)))‖ ≤ _ at h
    simpa only [hj, hpoint, add_zero, NNReal.coe_mul, dirDeriv] using h
  · intro i l
    have h := (h2 (j i) (j l)).norm_le 0 hzero
    have hscale := fderiv_fderiv_spine_rescale_apply (q := q) (p := p) (ρ := ρ) (x := 0)
      (by simpa only [smul_zero, add_zero] using hqat) (e (j i)) (e (j l))
    rw [smul_zero, add_zero, hρ, smul_eq_mul] at hscale
    change ‖fderiv ℝ (fun x : V ↦ fderiv ℝ (fun z : V ↦ q (p + ρ • z)) x (e (j l)))
      0 (e (j i))‖ ≤ _ at h
    have hqd := (hqat.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hEval :
        fderiv ℝ (fun x ↦ fderiv ℝ q x (e (j l))) p (e (j i)) =
          fderiv ℝ (fderiv ℝ q) p (e (j i)) (e (j l)) := by
      exact congrArg (fun T : V →L[ℝ] ℝ ↦ T (e (j i)))
        ((ContinuousLinearMap.apply ℝ ℝ (e (j l))).hasFDerivAt.comp p hqd.hasFDerivAt).fderiv
    rw [hρ] at h
    have hTrans :
        fderiv ℝ (fderiv ℝ q) p (e (j i)) (e (j l)) =
          fderiv ℝ (fderiv ℝ u) (A p) (A (e (j i))) (A (e (j l))) :=
      fderiv_fderiv_comp_clm_apply_of_contDiffAt A.toContinuousLinearMap u p
        (e (j i)) (e (j l)) huat
    rw [hscale, hEval, hTrans, ← dirDeriv_dirDeriv_eq_secondFDeriv huat, hpoint] at h
    simpa only [hj, add_zero, NNReal.coe_mul] using h

end Schauder
