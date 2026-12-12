import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonEuclideanSupportChart
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonWitnessSpineMetric

/-! # Euclidean inner products in the Simon chart coordinates -/

namespace Schauder.Analyticity

open scoped InnerProductSpace

noncomputable section

private theorem norm_sq_cast_source {m m' n l : ℕ} {L : Vec m' ≃L[ℝ] Point n × Vec l}
    (hm : m = m')
    (hL : ∀ x, ‖x‖ ^ 2 = (L x).1.1 ^ 2 + ‖(L x).1.2‖ ^ 2 + ‖(L x).2‖ ^ 2) :
    let T : Vec m ≃L[ℝ] Point n × Vec l := Eq.mpr (congrArg (fun a => Vec a ≃L[ℝ] Point n × Vec l) hm) L
    ∀ x : Vec m, ‖x‖ ^ 2 = (T x).1.1 ^ 2 + ‖(T x).1.2‖ ^ 2 + ‖(T x).2‖ ^ 2 := by
  subst m'
  exact hL

/-- The Euclidean source metric splits as the sum of the radial, axial, and
angular squared norms. -/
theorem norm_sq_simonEuclideanChartCoords {k l : ℕ} (n : ℕ) (hk : k = l+1)
    (z : Vec (k+n)) :
    let T := simonEuclideanChartCoords n hk
    ‖z‖ ^ 2 = (T z).1.1 ^ 2 + ‖(T z).1.2‖ ^ 2 + ‖(T z).2‖ ^ 2 := by
  let r₁ : Vec 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  let b := (splitCoords 1 n).trans (r₁.prodCongr (ContinuousLinearEquiv.refl ℝ (Vec n)))
  let T := (splitCoords (1+n) l).trans (b.prodCongr (ContinuousLinearEquiv.refl ℝ (Vec l)))
  have hr (x : Vec 1) : ‖x‖ ^ 2 = (r₁ x) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    rfl
  have hL (x : Vec ((1+n)+l)) :
      ‖x‖ ^ 2 = (T x).1.1 ^ 2 + ‖(T x).1.2‖ ^ 2 + ‖(T x).2‖ ^ 2 := by
    change ‖x‖ ^ 2 =
      (r₁ ((splitCoords 1 n) ((splitCoords (1+n) l) x).1).1) ^ 2 +
      ‖((splitCoords 1 n) ((splitCoords (1+n) l) x).1).2‖ ^ 2 +
      ‖((splitCoords (1+n) l) x).2‖ ^ 2
    rw [(finAddEquivProd_volume_and_norm (1+n) l).2 x,
      (finAddEquivProd_volume_and_norm 1 n).2 ((splitCoords (1+n) l) x).1,
      hr]
  have hdim : k+n = (1+n)+l := by omega
  exact norm_sq_cast_source hdim hL z

/-- The source inner product in radial, axial, and angular coordinates. -/
theorem inner_simonEuclideanChartCoords {k l : ℕ} (n : ℕ) (hk : k = l+1)
    (x y : Vec (k+n)) :
    let T := simonEuclideanChartCoords n hk
    ⟪x,y⟫_ℝ = (T x).1.1 * (T y).1.1 + ⟪(T x).1.2,(T y).1.2⟫_ℝ + ⟪(T x).2,(T y).2⟫_ℝ := by
  intro T
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  simp only [← pow_two]
  rw [norm_sq_simonEuclideanChartCoords n hk (x+y), norm_sq_simonEuclideanChartCoords n hk x,
    norm_sq_simonEuclideanChartCoords n hk y]
  simp only [map_add, Prod.fst_add, Prod.snd_add, norm_add_sq_real]
  ring

/-- The ambient inner product is the sum of the transverse and axial inner
products in split coordinates. -/
theorem inner_splitCoords_symm {d n : ℕ} (x y : Vec d × Vec n) :
    ⟪(splitCoords d n).symm x,(splitCoords d n).symm y⟫_ℝ = ⟪x.1,y.1⟫_ℝ + ⟪x.2,y.2⟫_ℝ := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add]
  simp only [← pow_two, norm_sq_splitCoords_symm, Prod.fst_add, Prod.snd_add, norm_add_sq_real]
  ring

end

end Schauder.Analyticity
