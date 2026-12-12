import Schauder.Geometry.Link.Spectral.LinkOrderOneJacobiEnergy
import Schauder.Geometry.Link.Spectral.LinkFiniteSmoothEigenmodes
import Schauder.Geometry.Link.Jets.LinkJetInnerProduct

/-! First-order geometric estimates for the Jacobi coefficients. -/

namespace Schauder

open MeasureTheory
open scoped ContDiff InnerProductSpace

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The smooth order-zero jet pairing is integration against link volume. -/
theorem inner_smoothLinkSobolev_zero (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u v : SmoothNormalSection A) :
    ⟪(smoothLinkSobolev A hsphere 0 u).val, (smoothLinkSobolev A hsphere 0 v).val⟫_ℝ =
      ∫ θ, ⟪(u.val θ).val, (v.val θ).val⟫_ℝ ∂A.riemannianVolume :=
  inner_smoothLinkJet_zero A u v _ _ (ae_smoothLinkSobolev A hsphere u)
    (ae_smoothLinkSobolev A hsphere v)

/-- Applying the shifted Jacobi operator multiplies the coefficient of each
smooth eigenmode by its shifted eigenvalue. -/
theorem inner_smoothLinkSobolev_zero_shiftedJacobi_eigenmode (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (shift μ : ℝ) (u v w : SmoothNormalSection A)
    (huv : ∀ (i : Fin A.count) (p : (A.param i).source), (v.val ((A.param i) p.val)).val =
      shift • (u.val ((A.param i) p.val)).val - linkJacobiAt A u i p)
    (hw : satisfies_link_eigen_equation A μ w) :
    ⟪(smoothLinkSobolev A hsphere 0 w).val, (smoothLinkSobolev A hsphere 0 v).val⟫_ℝ =
      (shift + μ) * ⟪(smoothLinkSobolev A hsphere 0 w).val,
        (smoothLinkSobolev A hsphere 0 u).val⟫_ℝ := by
  let z : SmoothNormalSection A :=
    ⟨fun θ => (shift + μ) • (w.val θ), fun i m => (w.property i m).const_smul (shift + μ)⟩
  have hz (i : Fin A.count) (p : (A.param i).source) : (z.val ((A.param i) p.val)).val =
      shift • (w.val ((A.param i) p.val)).val - linkJacobiAt A w i p := by
    change (shift + μ) • (w.val ((A.param i) p.val)).val = _
    rw [sub_eq_add_neg, hw i p, add_smul]
  rw [real_inner_comm (smoothLinkSobolev A hsphere 0 v).val (smoothLinkSobolev A hsphere 0 w).val,
    inner_smoothLinkSobolev_zero A hsphere v w,
    A.integral_inner_shiftedJacobi_eq hsphere shift u w v z huv hz,
    real_inner_comm (smoothLinkSobolev A hsphere 0 u).val (smoothLinkSobolev A hsphere 0 w).val,
    inner_smoothLinkSobolev_zero A hsphere u w]
  simp only [z, Submodule.coe_smul, real_inner_smul_right, integral_const_mul]

private theorem inner_finsetSmoothNormalSection_shifted (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {I : Type*} (F : Finset I) (c μ : I → ℝ)
    (U : I → SmoothNormalSection A) {b : I → LinkJetL2 A 0} (hb : Orthonormal ℝ b)
    (hrep : ∀ i, (smoothLinkSobolev A hsphere 0 (U i)).val = b i) (shift : ℝ) :
    ⟪(smoothLinkSobolev A hsphere 0 (finsetSmoothNormalSection A F c U)).val,
      (smoothLinkSobolev A hsphere 0
        (finsetSmoothNormalSection A F (fun i => (shift + μ i) * c i) U)).val⟫_ℝ =
      ∑ i ∈ F, (shift + μ i) * (c i) ^ 2 := by
  rw [smoothLinkSobolev_zero_finset_eigenmodes A hsphere F c U b hrep,
    smoothLinkSobolev_zero_finset_eigenmodes A hsphere F _ U b hrep, hb.inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.conj_to_real]
  ring

/-- The first-order norm of a finite orthonormal eigenmode sum is equivalent
to its shifted spectral norm. -/
theorem link_orderOne_finset_eigenmode_normSq_comparison (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (shift : ℝ)
    (henergy : ∀ (u v : SmoothNormalSection A),
      (∀ (j : Fin A.count) (p : (A.param j).source), (v.val ((A.param j) p.val)).val =
        shift • (u.val ((A.param j) p.val)).val - linkJacobiAt A u j p) →
      linkSobolevNormSq A 1 u ≤ (∫ θ, ⟪(u.val θ).val, (v.val θ).val⟫_ℝ ∂A.riemannianVolume) ∧
      (∫ θ, ⟪(u.val θ).val, (v.val θ).val⟫_ℝ ∂A.riemannianVolume) ≤ shift * linkSobolevNormSq A 1 u)
    {I : Type*} (F : Finset I) (c μ : I → ℝ) (U : I → SmoothNormalSection A)
    (hU : ∀ i, satisfies_link_eigen_equation A (μ i) (U i))
    {b : I → LinkJetL2 A 0} (hb : Orthonormal ℝ b)
    (hrep : ∀ i, (smoothLinkSobolev A hsphere 0 (U i)).val = b i) :
    linkSobolevNormSq A 1 (finsetSmoothNormalSection A F c U) ≤
      (∑ i ∈ F, (shift + μ i) * (c i) ^ 2) ∧
    (∑ i ∈ F, (shift + μ i) * (c i) ^ 2) ≤
      shift * linkSobolevNormSq A 1 (finsetSmoothNormalSection A F c U) := by
  let w := finsetSmoothNormalSection A F c U
  let z := finsetSmoothNormalSection A F (fun i => (shift + μ i) * c i) U
  have h := henergy w z (shiftedJacobi_finsetSmoothNormalSection A hsphere F c μ U hU shift)
  rw [← inner_smoothLinkSobolev_zero A hsphere w z] at h
  have heq := inner_finsetSmoothNormalSection_shifted A hsphere F c μ U hb hrep shift
  change ⟪(smoothLinkSobolev A hsphere 0 w).val, (smoothLinkSobolev A hsphere 0 z).val⟫_ℝ = _ at heq
  exact heq ▸ h

set_option maxHeartbeats 2200000 in
/-- Shifted Bessel inequality for a smooth section, obtained from positivity
after subtracting its finite orthogonal projection onto the Jacobi modes. -/
theorem sum_shifted_value_coeff_sq_le_orderOne_normSq (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (shift : ℝ)
    (henergy : ∀ (u v : SmoothNormalSection A),
      (∀ (j : Fin A.count) (p : (A.param j).source), (v.val ((A.param j) p.val)).val =
        shift • (u.val ((A.param j) p.val)).val - linkJacobiAt A u j p) →
      linkSobolevNormSq A 1 u ≤ (∫ θ, ⟪(u.val θ).val, (v.val θ).val⟫_ℝ ∂A.riemannianVolume) ∧
      (∫ θ, ⟪(u.val θ).val, (v.val θ).val⟫_ℝ ∂A.riemannianVolume) ≤ shift * linkSobolevNormSq A 1 u)
    {I : Type*} (F : Finset I) (μ : I → ℝ) (U : I → SmoothNormalSection A)
    (hU : ∀ i, satisfies_link_eigen_equation A (μ i) (U i))
    {b : I → LinkJetL2 A 0} (hb : Orthonormal ℝ b)
    (hrep : ∀ i, (smoothLinkSobolev A hsphere 0 (U i)).val = b i)
    (u v : SmoothNormalSection A)
    (huv : ∀ (j : Fin A.count) (p : (A.param j).source), (v.val ((A.param j) p.val)).val =
      shift • (u.val ((A.param j) p.val)).val - linkJacobiAt A u j p) :
    (∑ i ∈ F, (shift + μ i) * ⟪b i, (smoothLinkSobolev A hsphere 0 u).val⟫_ℝ ^ 2) ≤
      shift * linkSobolevNormSq A 1 u := by
  let X := (smoothLinkSobolev A hsphere 0 u).val
  let Y := (smoothLinkSobolev A hsphere 0 v).val
  let c (i : I) := ⟪b i, X⟫_ℝ
  let a (i : I) := (shift + μ i) * c i
  let w := finsetSmoothNormalSection A F c U
  let z := finsetSmoothNormalSection A F a U
  let W := (smoothLinkSobolev A hsphere 0 w).val
  let Z := (smoothLinkSobolev A hsphere 0 z).val
  let r : SmoothNormalSection A := ⟨fun θ => u.val θ - w.val θ,
    fun j m => (u.property j m).sub (w.property j m)⟩
  let q : SmoothNormalSection A := ⟨fun θ => v.val θ - z.val θ,
    fun j m => (v.property j m).sub (z.property j m)⟩
  have hchart (j : Fin A.count) (p : (A.param j).source) : (q.val ((A.param j) p.val)).val =
      shift • (r.val ((A.param j) p.val)).val - linkJacobiAt A r j p := by
    have hr (θ : Γ) : (r.val θ).val = (1 : ℝ) • (u.val θ).val + (-1 : ℝ) • (w.val θ).val := by
      change (u.val θ).val - (w.val θ).val = _
      simp only [one_smul, neg_smul, sub_eq_add_neg]
    rw [A.linkJacobiAt_linear_combination hsphere u w r 1 (-1) hr j p]
    change (v.val ((A.param j) p.val)).val - (z.val ((A.param j) p.val)).val =
      shift • ((u.val ((A.param j) p.val)).val - (w.val ((A.param j) p.val)).val) - _
    rw [huv j p, show (z.val ((A.param j) p.val)).val = _ from
      shiftedJacobi_finsetSmoothNormalSection A hsphere F c μ U hU shift j p]
    simp only [one_smul, neg_smul, smul_sub]
    abel
  have hrep_sub (x y t : SmoothNormalSection A) (ht : ∀ θ : Γ, t.val θ = x.val θ - y.val θ) :
      (smoothLinkSobolev A hsphere 0 t).val =
        (smoothLinkSobolev A hsphere 0 x).val - (smoothLinkSobolev A hsphere 0 y).val := by
    have ht' (θ : Γ) : t.val θ = (1 : ℝ) • x.val θ + (-1 : ℝ) • y.val θ := by
      rw [ht θ, one_smul, neg_smul, one_smul, sub_eq_add_neg]
    rw [smoothLinkSobolev_linear_combination A hsphere 0 x y t 1 (-1) ht']
    simp only [one_smul, neg_smul, Submodule.coe_add, Submodule.coe_neg, sub_eq_add_neg]
  have hnonneg : 0 ≤ ⟪X - W, Y - Z⟫_ℝ := by
    have hr := (henergy r q hchart).1
    rw [← norm_sq_smoothLinkSobolev A hsphere 1 r, ← inner_smoothLinkSobolev_zero A hsphere r q,
      hrep_sub u w r (fun _ => rfl), hrep_sub v z q (fun _ => rfl)] at hr
    exact (sq_nonneg _).trans hr
  have hW : W = ∑ i ∈ F, c i • b i :=
    smoothLinkSobolev_zero_finset_eigenmodes A hsphere F c U b hrep
  have hZ : Z = ∑ i ∈ F, a i • b i :=
    smoothLinkSobolev_zero_finset_eigenmodes A hsphere F a U b hrep
  let S := ∑ i ∈ F, (shift + μ i) * c i ^ 2
  have hXZ : ⟪X, Z⟫_ℝ = S := by
    rw [hZ, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right, real_inner_comm (b i) X]
    change ((shift + μ i) * c i) * c i = _
    ring
  have hWY : ⟪W, Y⟫_ℝ = S := by
    rw [hW, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := inner_smoothLinkSobolev_zero_shiftedJacobi_eigenmode A hsphere shift (μ i)
      u v (U i) huv (hU i)
    rw [hrep i] at h
    change ⟪b i, Y⟫_ℝ = (shift + μ i) * c i at h
    rw [real_inner_smul_left, h]
    ring
  have hWZ : ⟪W, Z⟫_ℝ = S :=
    inner_finsetSmoothNormalSection_shifted A hsphere F c μ U hb hrep shift
  have hupper := (henergy u v huv).2
  rw [← inner_smoothLinkSobolev_zero A hsphere u v] at hupper
  change ⟪X, Y⟫_ℝ ≤ _ at hupper
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hXZ, hWY, hWZ] at hnonneg
  change S ≤ shift * linkSobolevNormSq A 1 u
  linarith only [hnonneg, hupper]

end Schauder
