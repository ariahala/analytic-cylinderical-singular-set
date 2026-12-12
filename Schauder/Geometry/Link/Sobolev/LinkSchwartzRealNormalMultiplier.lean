import Schauder.Geometry.Link.Sobolev.LinkChartCutoffSobolevProduct
import Schauder.Analysis.Sobolev.SchwartzSobolevJetNorm
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv

/-! # Real vector multipliers for ambient Schwartz chart fields -/

namespace Schauder

open BesselPotentialSpace MeasureTheory
open scoped BesselPotentialSpace ContDiff LineDeriv SchwartzMap

noncomputable section

variable {l d : ℕ}

private def realPartCLM : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM

/-- Taking the real part coordinatewise does not increase an integer-order
Schwartz Sobolev norm. The value is regarded again as complex. -/
theorem norm_toBesselPotentialSpaceCLM_realPart_le (s : ℕ) (u : 𝓢(Vec l, ℂ)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2 (u.postcompCLM realPartCLM)‖ ≤
      ‖SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2 u‖ := by
  induction s generalizing u with
  | zero =>
      rw [Nat.cast_zero, ← BesselPotentialSpace.norm_toLp_eq, ← BesselPotentialSpace.norm_toLp_eq,
        SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero, SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [(u.postcompCLM realPartCLM).coeFn_toLp 2, u.coeFn_toLp 2] with x hx hy
      rw [hx, hy, SchwartzMap.postcompCLM_apply]
      exact (Complex.norm_real _).le.trans (Complex.abs_re_le_norm (u x))
  | succ s ih =>
      apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
      rw [Nat.cast_succ, schwartz_sobolev_succ_norm_sq, schwartz_sobolev_succ_norm_sq]
      apply add_le_add (pow_le_pow_left₀ (norm_nonneg _) (ih u) 2)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Finset.sum_le_sum
      intro i _
      rw [TauCeti.lineDerivOp_postcompCLM]
      exact pow_le_pow_left₀ (norm_nonneg _) (ih _) 2

private def complexCoordinateInclusion (b : Fin d) : ℂ →L[ℂ] ComplexVec d :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single b 1)

/-- Applying a smooth compactly supported real matrix to the real parts of
scalar Schwartz coordinates gives a vector Schwartz representative, uniformly
bounded in the chart Sobolev norm. Its support is contained in the support of
the matrix field. -/
theorem exists_schwartz_realNormalMultiplier (s : ℕ) (hs : Module.finrank ℝ (Vec l) < 2 * (s : ℝ))
    (M : Vec l → Vec d →L[ℝ] Vec d) (hM : ContDiff ℝ ∞ M) (hK : HasCompactSupport M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Fin d → 𝓢(Vec l, ℂ), ∃ W : 𝓢(Vec l, ComplexVec d),
      (∀ x, W x = euclideanOfReal (M x (WithLp.toLp 2 (fun c => (z c x).re)))) ∧
      tsupport W ⊆ tsupport M ∧
      ‖SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2 W‖ ≤
        C * ‖fun c => SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2 (z c)‖ := by
  classical
  let m (b c : Fin d) (x : Vec l) : ℂ := ((M x (EuclideanSpace.single c 1)) b : ℝ)
  have hm (b c : Fin d) : ContDiff ℝ ∞ (m b c) := by
    let L : Vec d →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj b)
    exact L.contDiff.comp (hM.clm_apply contDiff_const)
  have hmc (b c : Fin d) : HasCompactSupport (m b c) := by
    let L : (Vec d →L[ℝ] Vec d) →L[ℝ] ℂ :=
      (Complex.ofRealCLM.comp (EuclideanSpace.proj b)).comp
        (ContinuousLinearMap.apply ℝ (Vec d) (EuclideanSpace.single c (1 : ℝ)))
    exact hK.comp_left (map_zero L)
  let φ (b c : Fin d) := (hmc b c).toSchwartzMap (hm b c)
  let H := SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2 (E := Vec l) (F := ℂ)
  let V := SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2 (E := Vec l) (F := ComplexVec d)
  let P (b : Fin d) := BesselPotentialSpace.postcomp (Vec l) (s : ℝ) 2 (complexCoordinateInclusion b)
  let mulH := BesselPotentialSpace.mulCLM hs
  let K (b c : Fin d) := ‖P b‖ * ‖mulH (H (φ b c))‖
  let C := ∑ b : Fin d, ∑ c : Fin d, K b c
  have hC : 0 ≤ C := Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨C, hC, fun z => ?_⟩
  let R (c : Fin d) := (z c).postcompCLM realPartCLM
  let T (b c : Fin d) := SchwartzMap.smulLeftCLM ℂ (φ b c : Vec l → ℂ) (R c)
  let W₀ (b c : Fin d) := (T b c).postcompCLM (complexCoordinateInclusion b)
  let W := ∑ b : Fin d, ∑ c : Fin d, W₀ b c
  have hW (x : Vec l) : W x = euclideanOfReal (M x (WithLp.toLp 2 (fun c => (z c x).re))) := by
    let u : Vec d := WithLp.toLp 2 (fun c => (z c x).re)
    have hsum : M x u = ∑ c : Fin d, u c • M x (EuclideanSpace.single c 1) := by
      simpa only [map_sum, map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
        using congrArg (M x) ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr u).symm
    change W x = euclideanOfReal (M x u)
    rw [hsum]
    apply PiLp.ext
    intro b
    have hw (a c : Fin d) : (W₀ a c x) b = if b = a then m a c x * (R c x) else 0 := by
      change (complexCoordinateInclusion a (T a c x)) b = _
      rw [show T a c x = m a c x * R c x from
        SchwartzMap.smulLeftCLM_apply_apply (φ a c).hasTemperateGrowth _ _]
      change (m a c x * R c x) * ((EuclideanSpace.single a 1 : ComplexVec d) b) = _
      by_cases h : b = a <;> simp [h]
    have he : (euclideanOfReal (∑ c : Fin d, u c • M x (EuclideanSpace.single c 1))) b =
        ∑ c : Fin d, m b c x * R c x := by
      change ((EuclideanSpace.proj b : Vec d →L[ℝ] ℝ)
        (∑ c : Fin d, u c • M x (EuclideanSpace.single c 1)) : ℂ) = _
      simp [map_sum, map_smul, u, R, realPartCLM, m, mul_comm]
    rw [he]
    change (∑ a : Fin d, ∑ c : Fin d, W₀ a c) x b = _
    simp only [sum_apply]
    change (EuclideanSpace.proj b : ComplexVec d →L[ℂ] ℂ) (∑ a : Fin d, ∑ c : Fin d, W₀ a c x) = _
    simp only [map_sum]
    change (∑ a : Fin d, ∑ c : Fin d, (W₀ a c x) b) = _
    simp_rw [hw]
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
    · simp
    · intro a _ ha
      simp [Ne.symm ha]
  refine ⟨W, hW, ?_, ?_⟩
  · apply closure_mono
    intro x hx
    by_contra hm
    exact hx (by rw [hW, Function.notMem_support.mp hm, zero_apply]; rfl)
  have hBound (b c : Fin d) : ‖V (W₀ b c)‖ ≤ K b c * ‖fun a => H (z a)‖ := by
    have hT : H (T b c) = mulH (H (φ b c)) (H (R c)) :=
      toBesselPotentialSpaceCLM_smulLeftCLM_eq_mulCLM hs (φ b c) (R c)
    have hV : V (W₀ b c) = P b (H (T b c)) :=
      SchwartzMap.toBesselPotentialSpaceCLM_postcompCLM (complexCoordinateInclusion b) (T b c)
    rw [hV, hT]
    calc
      _ ≤ ‖P b‖ * ‖mulH (H (φ b c)) (H (R c))‖ := (P b).le_opNorm _
      _ ≤ ‖P b‖ * (‖mulH (H (φ b c))‖ * ‖H (R c)‖) := by gcongr; exact (mulH _).le_opNorm _
      _ ≤ K b c * ‖fun a => H (z a)‖ := by
        change _ ≤ (‖P b‖ * ‖mulH (H (φ b c))‖) * _
        rw [mul_assoc]
        gcongr
        exact (norm_toBesselPotentialSpaceCLM_realPart_le s (z c)).trans (norm_le_pi_norm _ c)
  change ‖V W‖ ≤ C * ‖fun c => H (z c)‖
  rw [show W = ∑ b : Fin d, ∑ c : Fin d, W₀ b c from rfl, map_sum]
  simp_rw [map_sum]
  calc
    _ ≤ ∑ b : Fin d, ∑ c : Fin d, ‖V (W₀ b c)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ b : Fin d, ∑ c : Fin d, K b c * ‖fun a => H (z a)‖ :=
      Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => hBound b c
    _ = _ := by simp only [C, Finset.sum_mul]

end
end Schauder
