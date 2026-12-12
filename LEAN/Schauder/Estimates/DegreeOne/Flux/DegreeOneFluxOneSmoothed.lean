import Schauder.Estimates.DegreeOne.Flux.DegreeOneFluxOneData
import Schauder.Estimates.DegreeOne.Flux.DegreeOneFluxMollifiedSlice
import Schauder.Estimates.DegreeOne.Height.DegreeOneHeightOneData

namespace Schauder

open MeasureTheory Set
open scoped BigOperators ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

variable {n d : ℕ} {α K : ℝ≥0}
variable {F : Ioo (0 : ℝ) 1 → Vec n → Vec d}

private theorem degree_one_forcing_slice_at (t : Ioo (0 : ℝ) 1) :
    degreeOneForcingSlice F t.1 = F t := by
  funext y
  simp [degreeOneForcingSlice, t.property]

private theorem degree_one_holder_of_joint_bound {U : Set (Point n)} (u : Point n → Vec d)
    (h : ∀ p ∈ U, ∀ q ∈ U, ‖u p - u q‖ ≤ (K : ℝ) * jointDist p q ^ (α : ℝ)) :
    HolderOnWith (K * (2 : ℝ≥0) ^ (α : ℝ)) α u U := by
  intro p hp q hq
  simp only [edist_nndist]
  rw [← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg, ← ENNReal.coe_mul,
    ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  simp only [NNReal.coe_mul, NNReal.coe_rpow, coe_nndist, dist_eq_norm, NNReal.coe_ofNat]
  calc
    ‖u p - u q‖ ≤ (K : ℝ) * jointDist p q ^ (α : ℝ) := h p hp q hq
    _ ≤ (K : ℝ) * (2 * ‖p - q‖) ^ (α : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
      apply Real.rpow_le_rpow (add_nonneg (abs_nonneg _) (norm_nonneg _)) _ α.coe_nonneg
      change |p.1 - q.1| + ‖p.2 - q.2‖ ≤ 2 * max ‖p.1 - q.1‖ ‖p.2 - q.2‖
      rw [two_mul, ← Real.norm_eq_abs]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _), mul_assoc]

private theorem degree_one_forcing_slice_holder
    (hInc : ∀ t s y w, ‖F t y - F s w‖ ≤
      (K : ℝ) * (|t.1 - s.1| + ‖y - w‖) ^ (α : ℝ)) (t : Ioo (0 : ℝ) 1) :
    HolderWith K α (F t) := by
  intro y w
  simp only [edist_nndist]
  rw [← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg, ← ENNReal.coe_mul,
    ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  simpa only [NNReal.coe_mul, NNReal.coe_rpow, coe_nndist, dist_eq_norm, sub_self,
    abs_zero, zero_add] using hInc t t y w

private theorem degree_one_trace_integrable {G : Vec n → Vec d} (hG : Continuous G)
    (p : Point n) :
    Integrable (fun ζ : Vec n => (standardTraceBump n).normed volume ζ • G (p.2 - p.1 • ζ)) := by
  have hshift : Continuous (fun ζ : Vec n => p.2 - p.1 • ζ) :=
    continuous_const.sub (continuous_id.const_smul p.1)
  exact ((standardTraceBump n).continuous_normed.smul
    (hG.comp hshift)).integrable_of_hasCompactSupport
      (standardTraceBump n).hasCompactSupport_normed.smul_right

theorem norm_degreeOneSmoothedSlice_le
    (hSize : ∀ t y, ‖F t y‖ ≤ (K : ℝ) * t.1 ^ (α : ℝ))
    (t : Ioo (0 : ℝ) 1) (y : Vec n) :
    ‖degreeOneSmoothedSlice F t.1 y‖ ≤ (K : ℝ) * t.1 ^ (α : ℝ) := by
  have he : degreeOneForcingSlice F t.1 = F t := by
    funext x
    simp [degreeOneForcingSlice, t.property]
  simpa only [degreeOneSmoothedSlice, he] using
    norm_traceMollify_le_of_bound (standardTraceBump n) (hSize t) (t.1, y)

theorem continuousOn_degreeOneSmoothedSlice (hα : 0 < α) (hα₁ : α < 1)
    (hInc : ∀ t s y w, ‖F t y - F s w‖ ≤
      (K : ℝ) * (|t.1 - s.1| + ‖y - w‖) ^ (α : ℝ)) :
    ContinuousOn (fun p : Point n => degreeOneSmoothedSlice F p.1 p.2)
      (Ioo (0 : ℝ) 1 ×ˢ (univ : Set (Vec n))) := by
  refine HolderOnWith.continuousOn (C := 2 * K * (2 : ℝ≥0) ^ (α : ℝ)) ?_ hα
  apply degree_one_holder_of_joint_bound (K := 2 * K)
  intro p hp q hq
  let t : Ioo (0 : ℝ) 1 := ⟨p.1, hp.1⟩
  let s : Ioo (0 : ℝ) 1 := ⟨q.1, hq.1⟩
  let φ := standardTraceBump n
  have hφ : φ.rOut ≤ 1 := le_rfl
  have ht := degree_one_forcing_slice_holder hInc t
  have hs := degree_one_forcing_slice_holder hInc s
  have hsub : traceMollify φ (F t) q - traceMollify φ (F s) q =
      traceMollify φ (fun y => F t y - F s y) q := by
    unfold traceMollify
    rw [← integral_sub (degree_one_trace_integrable (ht.continuous hα) q)
      (degree_one_trace_integrable (hs.continuous hα) q)]
    simp only [smul_sub, φ]
  have hfixed := traceMollify_holder φ hφ K α hα hα₁ ht p q
  have hchanged : ‖traceMollify φ (F t) q - traceMollify φ (F s) q‖ ≤
      (K : ℝ) * jointDist p q ^ (α : ℝ) := by
    rw [hsub]
    apply norm_traceMollify_le_of_bound
    intro y
    refine (hInc t s y y).trans ?_
    simp only [sub_self, norm_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _)
      (le_add_of_nonneg_right (norm_nonneg (p.2 - q.2))) α.coe_nonneg) K.coe_nonneg
  have hP : degreeOneSmoothedSlice F p.1 p.2 = traceMollify φ (F t) p := by
    change traceMollify φ (degreeOneForcingSlice F t.1) p = _
    rw [degree_one_forcing_slice_at]
  have hQ : degreeOneSmoothedSlice F q.1 q.2 = traceMollify φ (F s) q := by
    change traceMollify φ (degreeOneForcingSlice F s.1) q = _
    rw [degree_one_forcing_slice_at]
  rw [hP, hQ]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (traceMollify φ (F t) q) _).trans ?_
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_add, two_mul, add_mul] using
    add_le_add hfixed hchanged

theorem exists_degree_one_smoothed_slice_lipschitz
    (n : ℕ) (α : ℝ≥0) (hα : 0 < α) :
    ∃ L : ℝ≥0, ∀ (d : ℕ) (K : ℝ≥0) (F : Ioo (0 : ℝ) 1 → Vec n → Vec d),
      (∀ t y, ‖F t y‖ ≤ (K : ℝ) * t.1 ^ (α : ℝ)) →
      (∀ t s y w, ‖F t y - F s w‖ ≤
        (K : ℝ) * (|t.1 - s.1| + ‖y - w‖) ^ (α : ℝ)) →
      ∀ (t : Ioo (0 : ℝ) 1), ∀ y ∈ Metric.ball (0 : Vec n) 1,
        ∀ w ∈ Metric.ball (0 : Vec n) 1,
          ‖degreeOneSmoothedSlice F t.1 y - degreeOneSmoothedSlice F t.1 w‖ ≤
            (L : ℝ) * (K : ℝ) * t.1 ^ ((α : ℝ) - 1) * ‖y - w‖ := by
  obtain ⟨C, hC⟩ := degree_one_flux_mollified_slice_bounds n
  refine ⟨∑ i, C i, ?_⟩
  intro d K F hSize hInc t y hy w hw
  let φ := standardTraceBump n
  let S := traceMollify φ (F t)
  let f : Vec n → Vec d := fun v => S (t.1, v)
  let U : Set (Point n) := Ioo (0 : ℝ) 1 ×ˢ univ
  let J : Vec n →L[ℝ] Point n := ContinuousLinearMap.inr ℝ ℝ (Vec n)
  have hHolder := degree_one_forcing_slice_holder hInc t
  have hSmooth : ContDiffOn ℝ ∞ S U :=
    traceMollify_contDiffOn φ le_rfl (hHolder.continuous hα)
  have hDeriv (v : Vec n) : HasFDerivAt f ((fderiv ℝ S (t.1, v)).comp J) v := by
    have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
    have hSat := hSmooth.contDiffAt (hU.mem_nhds (show (t.1, v) ∈ U from ⟨t.2, mem_univ v⟩))
    exact (hSat.differentiableAt (by simp)).hasFDerivAt.comp v
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t.1 v)
  have hBounds := (hC hα t.1 t.2 (F t) hHolder (hSize t)).2
  have hOp (v : Vec n) (hv : v ∈ Metric.ball (0 : Vec n) 1) :
      ‖fderiv ℝ f v‖ ≤ (↑(∑ i, C i) : ℝ) * (K : ℝ) * t.1 ^ ((α : ℝ) - 1) := by
    rw [(hDeriv v).fderiv]
    have hC₀ : 0 ≤ (↑(∑ i, C i) : ℝ) := NNReal.coe_nonneg _
    have hB₀ : 0 ≤ (↑(∑ i, C i) : ℝ) * (K : ℝ) * t.1 ^ ((α : ℝ) - 1) :=
      mul_nonneg (mul_nonneg hC₀ K.coe_nonneg) (Real.rpow_nonneg t.2.1.le _)
    refine ContinuousLinearMap.opNorm_le_bound _ hB₀ ?_
    intro u
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    let D := (fderiv ℝ S (t.1, v)).comp J
    have hb (i : Fin n) : D (b i) = dirDeriv (tangentDir i) S (t.1, v) := by
      simp [D, b, J, EuclideanSpace.basisFun_apply, dirDeriv, tangentDir]
    change ‖D u‖ ≤ _
    calc
      ‖D u‖ = ‖∑ i, (u i) • D (b i)‖ := by
        have he := congrArg D (b.sum_repr u).symm
        simpa only [map_sum, map_smul, b, EuclideanSpace.basisFun_repr] using congrArg norm he
      _ ≤ ∑ i, ‖(u i) • D (b i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, (C i : ℝ) * ((K : ℝ) * t.1 ^ ((α : ℝ) - 1) * ‖u‖) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_smul, hb]
        calc
          _ ≤ ‖u‖ * ((C i : ℝ) * (K : ℝ) * t.1 ^ ((α : ℝ) - 1)) :=
            mul_le_mul (PiLp.norm_apply_le u i) (hBounds v hv i) (norm_nonneg _) (norm_nonneg _)
          _ = _ := by ring
      _ = _ := by push_cast; rw [← Finset.sum_mul]; ring
  have hEq (v : Vec n) : degreeOneSmoothedSlice F t.1 v = f v := by
    change traceMollify φ (degreeOneForcingSlice F t.1) (t.1, v) = _
    rw [degree_one_forcing_slice_at]
  rw [hEq, hEq]
  exact (convex_ball (0 : Vec n) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun v _ => (hDeriv v).differentiableAt) hOp hw hy

theorem degree_one_forcing_smoothed_difference_integrable
    (hα : 0 < α) (hα₁ : α < 1)
    (hSize : ∀ t y, ‖F t y‖ ≤ (K : ℝ) * t.1 ^ (α : ℝ))
    (hInc : ∀ t s y w, ‖F t y - F s w‖ ≤
      (K : ℝ) * (|t.1 - s.1| + ‖y - w‖) ^ (α : ℝ)) :
    IntegrableOn (fun p : Point n => p.1⁻¹ •
      (degreeOneForcingSlice F |p.1| p.2 - degreeOneSmoothedSlice F |p.1| p.2))
      (doubledUnit n : Set (Point n)) := by
  let f : Point n → Vec d := fun p => degreeOneForcingSlice F p.1 p.2 -
    degreeOneSmoothedSlice F p.1 p.2
  have hRaw : ContinuousOn (fun p : Point n => degreeOneForcingSlice F p.1 p.2)
      (cylinder n 1) := by
    refine HolderOnWith.continuousOn (C := K * (2 : ℝ≥0) ^ (α : ℝ)) ?_ hα
    apply degree_one_holder_of_joint_bound (K := K)
    intro p hp q hq
    simpa only [degreeOneForcingSlice, dite_eq_left hp.1, dite_eq_left hq.1, jointDist] using
      hInc ⟨p.1, hp.1⟩ ⟨q.1, hq.1⟩ p.2 q.2
  have hFC : ContinuousOn f (cylinder n 1) := hRaw.sub
    ((continuousOn_degreeOneSmoothedSlice hα hα₁ hInc).mono
      (fun _ hp => ⟨hp.1, mem_univ _⟩))
  have hFB (p : Point n) (hp : p ∈ cylinder n 1) :
      ‖f p‖ ≤ (↑(2 * K) : ℝ) * p.1 ^ (α : ℝ) := by
    have hR := hSize ⟨p.1, hp.1⟩ p.2
    have hS := norm_degreeOneSmoothedSlice_le hSize ⟨p.1, hp.1⟩ p.2
    have hR' : ‖degreeOneForcingSlice F p.1 p.2‖ ≤ (K : ℝ) * p.1 ^ (α : ℝ) := by
      simpa only [degreeOneForcingSlice, dite_eq_left hp.1] using hR
    refine (norm_sub_le _ _).trans ?_
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_add, two_mul, add_mul] using
      add_le_add hR' hS
  exact (degree_one_height_one_integrable_data hα hα₁ 0 (2 * K)
    (fun _ => 0) f continuous_const.continuousOn hFC (by simp) hFB).2.1

end

end Schauder
