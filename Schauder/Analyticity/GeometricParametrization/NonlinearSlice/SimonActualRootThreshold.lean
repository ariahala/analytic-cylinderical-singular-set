import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonPhysicalRootDisplacement
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonSliceEmbeddingModelBounds

/-! # A model-smallness threshold for the chosen Simon roots -/

namespace Schauder.Analyticity

open Metric Set

variable {d l k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- Choose the graph, gauge, and normal thresholds before the particular
solved annulus. If its data meet those thresholds, the actual chosen normal
has representatives in the prescribed physical root ball. -/
theorem HasSimonGaugeModelGeometry.exists_solvedAnnulus_roots_within_radius
    {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
    {U : Set ↥(linkDegreeOneSubspace A k)} {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}
    (hgeom : HasSimonGaugeModelGeometry A hsphere k n U v) (hU : IsOpen U) (h0 : 0 ∈ U)
    (hv : v 0 = 0) {μ : ℝ} (hμ : 0 < μ) :
    ∃ a : ℝ, 0 < a ∧
      ∀ {chart : NormalizedLinkChart A k} {M : VarifoldMeasure (d+n)}
        {Φ : Vec n → Vec d} {b : Vec n → chart.domain} {R η δ E : ℝ} {c : Point n}
        (u : SolvedSimonAnnulus chart hsphere M Φ b v R η δ c E),
        η ≤ 1/64 → (∀ p ∈ witnessParameterRegion Γ n 2, ‖u.horizontal p‖ ≤ a) →
        ∀ e ∈ ball ((1,0) : Point n) (1/8), ‖u.gauge e‖ ≤ a →
          (∀ θ : Γ, ‖u.normal e θ‖ ≤ a) →
          HasPhysicalAngularRoots (fun z => linkDirection (v z.1) z.2)
            (fun z => linkPolarNormalTransportAt (v z.1) z.2) u.horizontal μ e (u.gauge e) (u.normal e) := by
  let C := annularChartCover A
  obtain ⟨r, hr, _, _, K, hK, hModel⟩ := hgeom.exists_sliceEmbeddingModelBounds hU h0 hv C
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  let L := 4 + 3*K
  have hL : 0 < L := by dsimp only [L]; linarith only [hK]
  have hden : 0 < 3*L+1 := by positivity
  let a := min r (min 1 (μ/(3*L+1)))
  have ha : 0 < a := lt_min hr (lt_min zero_lt_one (div_pos hμ hden))
  have har : a ≤ r := min_le_left _ _
  have ha₁ : a ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have haD : (3*L+1)*a ≤ μ := by
    rw [mul_comm]
    exact (le_div_iff₀ hden).mp ((min_le_right _ _).trans (min_le_right _ _))
  have hLμ : 3*(L*a) < μ := by
    have h := mul_lt_mul_of_pos_right (show 3*L < 3*L+1 by linarith only []) ha
    rw [mul_assoc] at h
    exact h.trans_le haD
  have haμ : a < μ := by
    have h := mul_lt_mul_of_pos_right (show 1 < 3*L+1 by linarith only [hL]) ha
    rw [one_mul] at h
    exact h.trans_le haD
  refine ⟨a, ha, ?_⟩
  intro chart M Φ b R η δ E c u hη hSmall e he hGauge hNormal
  refine u.hasPhysicalAngularRoots_of_core_residual_small hη he hSmall ?_
  intro θ
  have hg₁ : ‖(u.gauge e).1‖ ≤ a := (le_max_left _ _).trans hGauge
  have hg₂ : ‖(u.gauge e).2‖ ≤ a := (le_max_right _ _).trans hGauge
  have hLabel : (u.gauge e).2 ∈ closedBall 0 r := mem_closedBall_zero_iff.mpr (hg₂.trans har)
  obtain ⟨i, p, hp, rfl⟩ := C.covers θ
  have hp' : p ∈ closedBall (C.center i) (2*C.radius i) :=
    closedBall_subset_closedBall (by linarith only [(C.good i).1]) (ball_subset_closedBall hp)
  have hDirection : ‖linkDirection (v (u.gauge e).2) (A.param (C.index i) p) -
      (A.param (C.index i) p).val‖ ≤ K*a :=
    ((hModel.direction i).value (u.gauge e).2 hLabel p hp').trans
      (mul_le_mul_of_nonneg_left hg₂ hK₀)
  let transport := linkPolarNormalTransportAt (v (u.gauge e).2) (A.param (C.index i) p)
  have hTransportError : ‖transport - 1‖ ≤ K :=
    ((hModel.transport i).value (u.gauge e).2 hLabel p hp').trans
      (mul_le_of_le_one_right hK₀ (hg₂.trans ha₁))
  have hTransport : ‖transport‖ ≤ K+1 := by
    calc
      ‖transport‖ = ‖transport - 1 + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖transport - 1‖ + ‖(1 : Vec d →L[ℝ] Vec d)‖ :=
        norm_add_le (transport - 1) (1 : Vec d →L[ℝ] Vec d)
      _ ≤ K+1 := add_le_add hTransportError (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Vec d))
  let w := u.normal e (A.param (C.index i) p)
  have hw : ‖w‖ ≤ a := hNormal _
  have hHeight : ‖transport w‖ ≤ (K+1)*a :=
    (transport.le_opNorm w).trans (mul_le_mul hTransport hw (norm_nonneg w) (by linarith only [hK]))
  have heNear : dist e.1 (1 : ℝ) < 1 / 8 := (le_max_left _ _).trans_lt (mem_ball.mp he)
  have heRad : e.1 ≤ 2 := by
    rw [Real.dist_eq, abs_lt] at heNear
    linarith only [heNear.2]
  have hDirectionWeighted : e.1 * ‖linkDirection (v (u.gauge e).2) (A.param (C.index i) p) -
      (A.param (C.index i) p).val‖ ≤ 2*(K*a) :=
    mul_le_mul heRad hDirection (norm_nonneg _) (by norm_num)
  apply max_lt ?_ (hw.trans_lt haμ)
  refine (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 3)).trans_lt hLμ
  have hErr := add_le_add (add_le_add (add_le_add hg₁ hDirectionWeighted) hHeight) (le_refl a)
  exact hErr.trans (by dsimp only [L]; nlinarith only [ha])

end Schauder.Analyticity
