import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonWitnessSpineAlignment
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonWitnessSpineMetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The nearest stratum point for the converse in Lemma 2.7 -/

namespace Schauder.Analyticity

open Set Metric
open scoped InnerProductSpace ContDiff

noncomputable section

variable {d n : ℕ}

private def spineGraphDistSq (Φ : Vec n → Vec d) (p : Vec d × Vec n) (y : Vec n) : ℝ :=
  ‖p.1 - Φ y‖ ^ 2 + ‖p.2 - y‖ ^ 2

private theorem exists_min_spineGraphDistSq (Φ : Vec n → Vec d) (p : Vec d × Vec n)
    {R : ℝ} (hR : 0 < R) {yBase : Vec n} (hyBase : yBase ∈ closedBall p.2 R)
    (hGap : spineGraphDistSq Φ p yBase < R ^ 2)
    (hΦ : ContinuousOn Φ (closedBall p.2 R)) :
    ∃ y ∈ ball p.2 R, IsMinOn (spineGraphDistSq Φ p) univ y := by
  have hD : ContinuousOn (spineGraphDistSq Φ p) (closedBall p.2 R) :=
    ((continuousOn_const.sub hΦ).norm.pow 2).add
      ((continuousOn_const.sub continuousOn_id).norm.pow 2)
  obtain ⟨y, _, hMin⟩ :=
    (isCompact_closedBall p.2 R).exists_isMinOn ⟨yBase, hyBase⟩ hD
  have hyGap := (isMinOn_iff.mp hMin yBase hyBase).trans_lt hGap
  have hySq : ‖p.2 - y‖ ^ 2 < R ^ 2 :=
    lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg _)) hyGap
  have hyNorm := (sq_lt_sq₀ (norm_nonneg _) hR.le).mp hySq
  refine ⟨y, ?_, isMinOn_iff.mpr fun z _ => ?_⟩
  · simpa only [mem_ball, dist_eq_norm, norm_sub_rev] using hyNorm
  · by_cases hz : z ∈ closedBall p.2 R
    · exact isMinOn_iff.mp hMin z hz
    · have hNorm : R ≤ ‖p.2 - z‖ := by
        simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using (not_le.mp hz).le
      have hSq := (sq_le_sq₀ hR.le (norm_nonneg _)).mpr hNorm
      exact hyGap.le.trans (hSq.trans (le_add_of_nonneg_left (sq_nonneg _)))

private theorem adjoint_sub_add_eq_zero_of_isLocalMin_spineGraphDistSq
    (Φ : Vec n → Vec d) (p : Vec d × Vec n) {y : Vec n}
    (hΦ : DifferentiableAt ℝ Φ y) (hMin : IsLocalMin (spineGraphDistSq Φ p) y) :
    (fderiv ℝ Φ y).adjoint (p.1 - Φ y) + (p.2 - y) = 0 := by
  let L := fderiv ℝ Φ y
  have h₁ := ((hasFDerivAt_const (𝕜 := ℝ) p.1 y).sub hΦ.hasFDerivAt).norm_sq
  have h₂ := ((hasFDerivAt_const (𝕜 := ℝ) p.2 y).sub (hasFDerivAt_id y)).norm_sq
  have hDeriv := h₁.add h₂
  apply ext_inner_right (𝕜 := ℝ)
  intro v
  have hZero := congrArg (fun T : Vec n →L[ℝ] ℝ => T v)
    (hDeriv.fderiv.symm.trans hMin.fderiv_eq_zero)
  have hInner : 2 • -⟪p.1 - Φ y, L v⟫_ℝ + 2 • -⟪p.2 - y, v⟫_ℝ = 0 := by
    simpa only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, zero_apply,
      zero_sub, neg_apply, ContinuousLinearMap.id_apply, Pi.sub_apply, id_eq,
      innerSL_apply_apply, inner_neg_right] using hZero
  rw [← L.adjoint_inner_left, two_smul, two_smul] at hInner
  rw [inner_add_left, inner_zero_left]
  change ⟪L.adjoint (p.1 - Φ y), v⟫_ℝ + ⟪p.2 - y, v⟫_ℝ = 0
  linarith only [hInner]


variable {l k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- A point in a small box off the density stratum has a Euclidean nearest
stratum point. At that point its aligned displacement is horizontal and has
transverse norm equal to the nearest distance. This is the choice of center
and scale in the converse of Lemma 2.7. -/
theorem SimonData.exists_nearestStratumPoint_of_mem_small_box
    {chart : NormalizedLinkChart A k} {M : VarifoldMeasure (d + n)}
    {Φ : Vec n → Vec d} {b : Vec n → chart.domain} {σ τ C ε : ℝ}
    {bound : ℕ → ℝ → ℝ} (h : SimonData chart M Φ b σ τ C ε bound)
    (hτ : 0 < τ) {X : Vec (d + n)} (hX : splitCoords d n X ∈ box d n (τ / 128))
    (hOff : X ∉ densityStratum (k + n) M (surfaceVarifold (k + n) (modelCylinder Γ n))) :
    ∃ y ∈ ball (0 : Vec n) τ,
      let Y := (splitCoords d n).symm (Φ y, y)
      let S := densityStratum (k + n) M (surfaceVarifold (k + n) (modelCylinder Γ n))
      let ρ := dist X Y
      let a := inverseSpineRotation (fderiv ℝ Φ y) (splitCoords d n X - (Φ y, y))
      Y ∈ S ∧ IsMinOn (dist X) S Y ∧ 0 < ρ ∧ ρ < τ / 16 ∧ a.2 = 0 ∧ ‖a.1‖ = ρ := by
  let p := splitCoords d n X
  let S := densityStratum (k + n) M (surfaceVarifold (k + n) (modelCylinder Γ n))
  have hp₁ : ‖p.1‖ < τ / 128 := by
    simpa only [mem_ball, dist_zero_right] using hX.1
  have hp₂ : ‖p.2‖ < τ / 128 := by
    simpa only [mem_ball, dist_zero_right] using hX.2
  have hD₀ : spineGraphDistSq Φ p 0 < (τ / 16) ^ 2 := by
    have h₁ := (sq_lt_sq₀ (norm_nonneg p.1) (show 0 ≤ τ / 128 by positivity)).mpr hp₁
    have h₂ := (sq_lt_sq₀ (norm_nonneg p.2) (show 0 ≤ τ / 128 by positivity)).mpr hp₂
    rw [spineGraphDistSq, h.graph_zero, sub_zero, sub_zero]
    linarith only [h₁, h₂, sq_nonneg τ]
  have hGap : spineGraphDistSq Φ p 0 < (τ / 2) ^ 2 :=
    hD₀.trans ((sq_lt_sq₀ (by positivity) (by positivity)).mpr (by linarith only [hτ]))
  have hClosed : closedBall p.2 (τ / 2) ⊆ ball (0 : Vec n) τ := by
    intro z hz
    have hz' : dist z p.2 ≤ τ / 2 := mem_closedBall.mp hz
    have hTriangle := dist_triangle z p.2 0
    rw [dist_zero_right, dist_zero_right] at hTriangle
    exact mem_ball.mpr (by rw [dist_zero_right]; linarith only [hTriangle, hz', hp₂, hτ])
  have hOpen : ball (0 : Vec n) τ ⊆ ball 0 (2 * τ) :=
    ball_subset_ball (by linarith only [hτ])
  have hBase : (0 : Vec n) ∈ closedBall p.2 (τ / 2) := by
    rw [mem_closedBall, dist_comm, dist_zero_right]
    linarith only [hp₂, hτ]
  obtain ⟨y, hyNear, hMin⟩ := exists_min_spineGraphDistSq Φ p (by positivity) hBase hGap
    (h.graph_c1.continuousOn.mono (hClosed.trans hOpen))
  have hy : y ∈ ball 0 τ := hClosed (ball_subset_closedBall hyNear)
  have hy' := hOpen hy
  let Y := (splitCoords d n).symm (Φ y, y)
  have hY : Y ∈ S := by
    have hGraph : (Φ y, y) ∈ stratumGraph Φ (2 * τ) := ⟨y, hy', rfl⟩
    rw [← h.density_graph] at hGraph
    obtain ⟨Z, hZ, hZY⟩ := hGraph.1
    have hEq : Z = Y := (splitCoords d n).injective
      (hZY.trans ((splitCoords d n).apply_symm_apply _).symm)
    exact hEq ▸ hZ
  have hDist (z : Vec n) :
      dist X ((splitCoords d n).symm (Φ z, z)) ^ 2 = spineGraphDistSq Φ p z := by
    rw [dist_sq_splitCoords, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hρSq : dist X Y ^ 2 < (τ / 16) ^ 2 :=
    (hDist y).trans_lt ((isMinOn_iff.mp hMin 0 (mem_univ _)).trans_lt hD₀)
  have hNearest : IsMinOn (dist X) S Y := by
    refine isMinOn_iff.mpr fun Z hZ => (sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_
    by_cases hBox : splitCoords d n Z ∈ box d n (2 * τ)
    · have hGraph : splitCoords d n Z ∈ stratumGraph Φ (2 * τ) :=
        h.density_graph ▸ ⟨⟨Z, hZ, rfl⟩, hBox⟩
      obtain ⟨z, _, hEq⟩ := hGraph
      have hZEq : (splitCoords d n).symm (Φ z, z) = Z := by
        change (Φ z, z) = splitCoords d n Z at hEq
        rw [hEq, ContinuousLinearEquiv.symm_apply_apply]
      rw [← hZEq, hDist y, hDist z]
      exact isMinOn_iff.mp hMin z (mem_univ _)
    · let q := splitCoords d n Z
      have hOutside : ¬ (‖q.1‖ < 2 * τ ∧ ‖q.2‖ < 2 * τ) := by
        simpa only [box, mem_prod, mem_ball, dist_zero_right] using hBox
      have hFar : τ / 16 ≤ ‖p.1 - q.1‖ ∨ τ / 16 ≤ ‖p.2 - q.2‖ := by
        rcases not_and_or.mp hOutside with h₁ | h₂
        · left
          have hTriangle : ‖q.1‖ - ‖p.1‖ ≤ ‖q.1 - p.1‖ := norm_sub_norm_le _ _
          rw [norm_sub_rev] at hTriangle
          linarith only [not_lt.mp h₁, hp₁, hτ, hTriangle]
        · right
          have hTriangle : ‖q.2‖ - ‖p.2‖ ≤ ‖q.2 - p.2‖ := norm_sub_norm_le _ _
          rw [norm_sub_rev] at hTriangle
          linarith only [not_lt.mp h₂, hp₂, hτ, hTriangle]
      rw [dist_sq_splitCoords X Z]
      change dist X Y ^ 2 ≤ ‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2
      exact hρSq.le.trans (hFar.elim
        (fun h₁ => ((sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr h₁).trans
          (le_add_of_nonneg_right (sq_nonneg _)))
        (fun h₂ => ((sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr h₂).trans
          (le_add_of_nonneg_left (sq_nonneg _))))
  have hDiff : DifferentiableAt ℝ Φ y :=
    ((h.graph_c1 y hy').contDiffAt (isOpen_ball.mem_nhds hy')).differentiableAt (by simp)
  have hNormal := adjoint_sub_add_eq_zero_of_isLocalMin_spineGraphDistSq Φ p hDiff
    (hMin.isLocalMin Filter.univ_mem)
  let a := inverseSpineRotation (fderiv ℝ Φ y) (p - (Φ y, y))
  have hAx : a.2 = 0 :=
    inverseSpineRotation_snd_eq_zero_of_adjoint_add_eq_zero _ _ hNormal
  have hLen := norm_sq_inverseSpineRotation_add (fderiv ℝ Φ y) (p - (Φ y, y))
  change ‖a.1‖ ^ 2 + ‖a.2‖ ^ 2 = spineGraphDistSq Φ p y at hLen
  rw [hAx, norm_zero, zero_pow (by decide), add_zero, ← hDist y] at hLen
  exact ⟨y, hy, hY, hNearest, dist_pos.mpr (fun hEq => hOff (hEq.symm ▸ hY)),
    (sq_lt_sq₀ dist_nonneg (by positivity)).mp hρSq, hAx,
    (sq_eq_sq₀ (norm_nonneg _) dist_nonneg).mp hLen⟩

end

end Schauder.Analyticity
