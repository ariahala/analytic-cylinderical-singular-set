import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeCenterEstimate
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceIntersectionOverlap

/-! # The uniform zero-trial displacement bound on a compact physical annulus -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped Topology

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {B : Type*} [Zero B]

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 70000 in
/-- Encode a physical zero-trial root in the chart of an anchor point.
The chart neighborhood controls both the prescribed point and the horizontal
point in the root, so a bound on the height alone controls the displacement. -/
theorem exists_local_unitAnnulusPhysicalCenterDisplacementEstimate
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (p₀ : Vec l) (hp₀ : p₀ ∈ (A.param i).source)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (y₀ : Vec n)
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    (hModel : ∀ θ : Γ, Θ (0, θ) = θ.val ∧ T (0, θ) = 1)
    {G : Set (ℝ × Vec l × Vec n)} (hG : IsOpen G) (hG₀ : (r₀, p₀, y₀) ∈ G) :
    ∃ (gain η : ℝ), 0 < gain ∧ 0 < η ∧ ∃ O : Set (UnitAnnulusPhysicalBase Γ n),
      IsOpen O ∧ (r₀, A.param i p₀, y₀) ∈ O ∧
        ∀ x ∈ O, ∀ (u : UnitAnnulusPhysicalBase Γ n → Vec d) (ζ : ℝ),
          (∀ q ∈ G, ‖unitAnnulusHorizontalChartField A i u q‖ ≤ ζ) →
          ∀ z ∈ ball (unitAnnulusPhysicalModel x) η,
            UnitAnnulusPhysicalIsRoot Θ T u 0 0 x z → ‖z.2.2‖ ≤ gain * ζ := by
  let e := A.param i
  let x₀ : UnitAnnulusPhysicalBase Γ n := (r₀, e p₀, y₀)
  let X := UnitAnnulusSliceUnknowns A i p₀
  let z₀ : X := (r₀, p₀, 0)
  obtain ⟨R, gain, hR, hGain, hChart⟩ :=
    exists_unitAnnulusChart_centerDisplacementEstimate A hsphere i p₀ hp₀ r₀ hr₀
  obtain ⟨V, hV, hpV, _, _, hFiber⟩ :=
    exists_unitAnnulusBaseNormalCoordinates A i p₀ hsphere hp₀
  let pull (x : UnitAnnulusPhysicalBase Γ n) : ℝ × Vec l × Vec n :=
    (x.1, e.symm x.2.1, x.2.2)
  let chartModel (x : UnitAnnulusPhysicalBase Γ n) : X :=
    (x.1, e.symm x.2.1, 0)
  have he₀ : e p₀ ∈ e.target := e.map_source hp₀
  have hInv : ContinuousAt (fun x : UnitAnnulusPhysicalBase Γ n => e.symm x.2.1) x₀ :=
    (e.continuousAt_symm he₀).comp_of_eq continuousAt_snd.fst rfl
  have hPull : ContinuousAt pull x₀ :=
    continuousAt_fst.prodMk (hInv.prodMk continuousAt_snd.snd)
  have hChartModel : ContinuousAt chartModel x₀ :=
    continuousAt_fst.prodMk (hInv.prodMk continuousAt_const)
  have hAngleAt : ContinuousAt (fun x : UnitAnnulusPhysicalBase Γ n => x.2.1) x₀ :=
    continuousAt_snd.fst
  have hTarget : ∀ᶠ x in 𝓝 x₀, x.2.1 ∈ e.target :=
    hAngleAt.eventually_mem (e.open_target.mem_nhds he₀)
  have hVnear : ∀ᶠ x in 𝓝 x₀, e.symm x.2.1 ∈ V := by
    apply hInv.eventually_mem
    change V ∈ 𝓝 (e.symm (e p₀))
    rw [e.left_inv hp₀]
    exact hV.mem_nhds hpV
  have hGnear : ∀ᶠ x in 𝓝 x₀, pull x ∈ G := by
    apply hPull.eventually_mem
    change G ∈ 𝓝 (r₀, e.symm (e p₀), y₀)
    rw [e.left_inv hp₀]
    exact hG.mem_nhds hG₀
  have hRnear : ∀ᶠ x in 𝓝 x₀, chartModel x ∈ ball z₀ R := by
    apply hChartModel.eventually_mem
    change ball z₀ R ∈ 𝓝 ((r₀, e.symm (e p₀), 0) : X)
    rw [e.left_inv hp₀]
    exact ball_mem_nhds _ hR
  have hNear : {x : UnitAnnulusPhysicalBase Γ n |
      x.2.1 ∈ e.target ∧ e.symm x.2.1 ∈ V ∧ pull x ∈ G ∧ chartModel x ∈ ball z₀ R}
      ∈ 𝓝 x₀ := by
    filter_upwards [hTarget, hVnear, hGnear, hRnear] with x hx hVx hGx hRx
    exact ⟨hx, hVx, hGx, hRx⟩
  obtain ⟨s, hs, hNeighborhood⟩ := Metric.mem_nhds_iff.mp hNear
  let η := min (s / 2) R
  refine ⟨gain, η, hGain, lt_min (half_pos hs) hR, ball x₀ (s / 2), isOpen_ball,
    mem_ball_self (half_pos hs), ?_⟩
  intro x hx u ζ hu z hz hRoot
  let x' : UnitAnnulusPhysicalBase Γ n := (z.1, z.2.1, x.2.2)
  have hzDist : dist z.1 x.1 < η ∧ dist z.2.1 x.2.1 < η ∧ ‖z.2.2‖ < η := by
    simpa only [Metric.mem_ball, unitAnnulusPhysicalModel, Prod.dist_eq, dist_zero_right, max_lt_iff] using hz
  have hx'dist : dist x' x < s / 2 := by
    change dist (z.1, z.2.1, x.2.2) x < s / 2
    rw [Prod.dist_eq, Prod.dist_eq]
    exact max_lt (hzDist.1.trans_le (min_le_left _ _))
      (max_lt (hzDist.2.1.trans_le (min_le_left _ _)) (by simpa only [dist_self] using half_pos hs))
  have hx' : x' ∈ ball x₀ s := by
    apply Metric.mem_ball.mpr
    exact ((dist_triangle x' x x₀).trans_lt
      (add_lt_add hx'dist (mem_ball.mp hx))).trans_eq (add_halves _)
  have hxLarge : x ∈ ball x₀ s :=
    ball_subset_ball (half_le_self hs.le) hx
  obtain ⟨hxTarget, hxV, _, hxR⟩ := hNeighborhood hxLarge
  obtain ⟨hx'Target, _, hx'G, hx'R⟩ := hNeighborhood hx'
  let p := e.symm x.2.1
  obtain ⟨L, hL⟩ := hFiber p hxV
  have hp : e p = x.2.1 := e.right_inv hxTarget
  have hν : z.2.2 ∈ sphericalNormalFiber Γ (e p) := by
    rw [hp]
    exact hRoot.1
  let enc := unitAnnulusEncodeIntersectionRoot A i L z hν
  have hx'Pair : dist z.1 r₀ < R ∧ dist (e.symm z.2.1) p₀ < R := by
    have h := mem_ball.mp hx'R
    change dist ((z.1, e.symm z.2.1, 0) : X) (r₀, p₀, 0) < R at h
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff] at h
    exact ⟨h.1, h.2.1⟩
  have hEnc : enc ∈ ball z₀ R := by
    change dist (unitAnnulusEncodeIntersectionRoot A i L z hν) (r₀, p₀, 0) < R
    rw [unitAnnulusEncodeIntersectionRoot_dist_model]
    exact max_lt hx'Pair.1 (max_lt hx'Pair.2 (hzDist.2.2.trans_le (min_le_right _ _)))
  have hDecode := unitAnnulusDecodeIntersectionRoot_encode A i L hL z hx'Target hν
  have hNormal : unitAnnulusBaseNormalCoordinates A i p₀ p enc.2.2.val = z.2.2 :=
    congrArg (fun w : UnitAnnulusPhysicalRoot Γ => w.2.2) hDecode
  have hAngle : e enc.2.1 = z.2.1 := e.right_inv hx'Target
  have hC₀ : ‖u x'‖ ≤ ζ := by
    have h := hu (pull x') hx'G
    change ‖u (z.1, e (e.symm z.2.1), x.2.2)‖ ≤ ζ at h
    rw [e.right_inv hx'Target] at h
    exact h
  have hCenter :
      enc.1 • (e enc.2.1).val - unitAnnulusBaseNormalCoordinates A i p₀ p enc.2.2.val -
        x.1 • (e p).val + u x' = 0 := by
    have h := hRoot.2
    change z.1 • z.2.1.val + u x' -
      ((0 : Vec d) + x.1 • Θ (0, x.2.1) + T (0, x.2.1) z.2.2) = 0 at h
    rw [zero_add, (hModel x.2.1).1, (hModel x.2.1).2, one_apply_eq_self] at h
    rw [hNormal, hAngle, hp]
    change z.1 • z.2.1.val - z.2.2 - x.1 • x.2.1.val + u x' = 0
    rw [show z.1 • z.2.1.val - z.2.2 - x.1 • x.2.1.val + u x' =
      z.1 • z.2.1.val + u x' - (x.1 • x.2.1.val + z.2.2) by abel]
    exact h
  have hBound := (hChart x.1 p hxR enc hEnc (u x') hCenter).2
  rw [hNormal] at hBound
  exact hBound.trans (mul_le_mul_of_nonneg_left hC₀ hGain.le)

/-- A finite cover of the compact annulus core gives one displacement bound
and one physical root radius for all zero-trial intersections. The bound
uses only the uniform chartwise value tolerance of the horizontal graph. -/
theorem exists_uniform_unitAnnulusPhysicalCenterDisplacementEstimate
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (rMin rMax baseRadius : ℝ) (hrMin : 0 < rMin)
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    (hModel : ∀ θ : Γ, Θ (0, θ) = θ.val ∧ T (0, θ) = 1)
    (G : Fin C.count → Set (ℝ × Vec l × Vec n)) (hG : ∀ j, IsOpen (G j))
    (hCore : ∀ j, unitAnnulusClosedChartCore C j rMin rMax baseRadius ⊆ G j) :
    let K := unitAnnulusClosedPhysicalCore Γ n rMin rMax baseRadius
    ∃ (gain η : ℝ), 0 < gain ∧ 0 < η ∧ ∀ x ∈ K,
      ∀ (u : UnitAnnulusPhysicalBase Γ n → Vec d) (ζ : ℝ), 0 ≤ ζ →
        (∀ j, ∀ q ∈ G j, ‖unitAnnulusHorizontalChartField A (C.index j) u q‖ ≤ ζ) →
        ∀ z ∈ ball (unitAnnulusPhysicalModel x) η,
          UnitAnnulusPhysicalIsRoot Θ T u 0 0 x z → ‖z.2.2‖ ≤ gain * ζ := by
  classical
  let K := unitAnnulusClosedPhysicalCore Γ n rMin rMax baseRadius
  have hLocal (x₀ : K) :
      ∃ (gain η : ℝ), 0 < gain ∧ 0 < η ∧ ∃ O : Set (UnitAnnulusPhysicalBase Γ n),
        IsOpen O ∧ x₀.val ∈ O ∧ ∀ x ∈ O,
          ∀ (u : UnitAnnulusPhysicalBase Γ n → Vec d) (ζ : ℝ),
            (∀ j, ∀ q ∈ G j, ‖unitAnnulusHorizontalChartField A (C.index j) u q‖ ≤ ζ) →
            ∀ z ∈ ball (unitAnnulusPhysicalModel x) η,
              UnitAnnulusPhysicalIsRoot Θ T u 0 0 x z → ‖z.2.2‖ ≤ gain * ζ := by
    obtain ⟨j, p, hr, hp, hθ, hG₀⟩ :=
      exists_chart_at_unitAnnulusClosedPhysicalCore C hrMin G hCore x₀.property
    obtain ⟨gain, η, hGain, hη, O, hO, hSelf, hEst⟩ :=
      exists_local_unitAnnulusPhysicalCenterDisplacementEstimate A hsphere (C.index j) p hp
        x₀.val.1 hr x₀.val.2.2 Θ T hModel (hG j) hG₀
    have hCenter : (x₀.val.1, A.param (C.index j) p, x₀.val.2.2) = x₀.val :=
      Prod.ext rfl (Prod.ext hθ rfl)
    exact ⟨gain, η, hGain, hη, O, hO, hCenter ▸ hSelf,
      fun x hx u ζ hu => hEst x hx u ζ (hu j)⟩
  choose gain η hGain hη O hO hSelf hEst using hLocal
  obtain ⟨δ, hδ, patches, hCover, hBound⟩ :=
    exists_indexed_finset_subcover_with_le (fun _ : Unit => K)
      (fun _ => isCompact_unitAnnulusClosedPhysicalCore A n rMin rMax baseRadius)
      (fun _ => O) (fun _ => hO) (fun _ => hSelf)
      (fun _ c => min (η c) (gain c)⁻¹) (fun _ c => lt_min (hη c) (inv_pos.mpr (hGain c)))
  refine ⟨δ⁻¹, δ, inv_pos.mpr hδ, hδ, ?_⟩
  intro x hx u ζ hζ hu z hz hRoot
  have hxCover : x ∈ ⋃ c ∈ patches (), O c := hCover () hx
  obtain ⟨c, hc⟩ := mem_iUnion.mp hxCover
  obtain ⟨hcPatch, hxO⟩ := mem_iUnion.mp hc
  have hRadius : δ ≤ η c := (hBound () c hcPatch).trans (min_le_left _ _)
  have hGainBound : gain c ≤ δ⁻¹ := by
    simpa only [inv_inv] using inv_anti₀ hδ ((hBound () c hcPatch).trans (min_le_right _ _))
  exact (hEst c x hxO u ζ hu z (ball_subset_ball hRadius hz) hRoot).trans
    (mul_le_mul_of_nonneg_right hGainBound hζ)

end Schauder.Analyticity
