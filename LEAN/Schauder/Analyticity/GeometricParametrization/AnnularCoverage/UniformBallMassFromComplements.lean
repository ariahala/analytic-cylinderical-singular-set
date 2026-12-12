import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonCompactRegularTubeMass
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationarySupportBallMass

/-! # Near-unit upper masses from total and complementary mass estimates -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

open private areaDensity_one_tendsto_normalizedBallMass from Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationarySupportBallMass
open private real_ball_lt_of_normalizedMass_monotone_of_subset from Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonCompactRegularTubeMass

variable {D N : ℕ} {ι : Type*} {ℱ : Filter ι} {μ : Measure (Vec D)} {ν : ι → Measure (Vec D)}

/-- A near-model upper bound on the total mass, together with lower bounds
on open complements, gives upper bounds on a ball at any density-one point
inside the unit ball. -/
private theorem exists_eventually_real_ball_lt_of_complement_lower
    [IsLocallyFiniteMeasure μ]
    (hFin : ∀ i, ν i (ball 0 1) ≠ ⊤)
    (hTotal : ∀ a > 0, ∀ᶠ i in ℱ, (ν i).real (ball 0 1) < μ.real (ball 0 1) + a)
    (hLower : ∀ E, IsOpen E → E ⊆ ball 0 1 → ∀ a > 0,
      ∀ᶠ i in ℱ, μ.real E - a < (ν i).real E)
    {z : Vec D} (hz : z ∈ ball 0 1) (hDensity : HasAreaDensity N μ z 1) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, closedBall z r ⊆ ball 0 1 ∧ ∀ᶠ i in ℱ,
      (ν i).real (ball z r) < (1 + η) * (volume : Measure (Vec N)).real (ball 0 1) * r ^ N := by
  let ω := (volume : Measure (Vec N)).real (ball 0 1)
  have hω : 0 < ω := ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  let Q (b : ℝ) := (1 + η/4) * (1+b)^N
  have hQ : Continuous Q := by unfold Q; fun_prop
  have hQ₀ : Q 0 < 1 + η/2 := by simp only [Q, add_zero, one_pow, mul_one]; linarith only [hη]
  have hPos : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b := self_mem_nhdsWithin
  obtain ⟨b,hb,hbQ⟩ := (hPos.and
    (hQ.continuousAt.continuousWithinAt.eventually (Iio_mem_nhds hQ₀))).exists
  have hLimit := areaDensity_one_tendsto_normalizedBallMass hDensity
  have hCut : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 - ‖z‖ :=
    nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr (mem_ball_zero_iff.mp hz)))
  have hBallLimit := hLimit.eventually (Iio_mem_nhds
    (show ω < (1+η/4)*ω by nlinarith only [mul_pos (show 0 < η/4 by positivity) hω]))
  obtain ⟨R,hR,hRsmall,hMass⟩ := (hPos.and (hCut.and hBallLimit)).exists
  let r := R / (1+b)
  have hr : 0 < r := div_pos hR (by positivity)
  have hrR : r < R := (div_lt_iff₀ (by positivity : 0 < 1+b)).2 (by nlinarith only [mul_pos hR hb])
  have hRin : ball z R ⊆ ball 0 1 := ball_subset_ball' (by
    rw [dist_zero_right]; linarith only [hRsmall])
  have hrIn : closedBall z r ⊆ ball 0 1 := (closedBall_subset_ball hrR).trans hRin
  have hModel : μ.real (closedBall z r) < (1+η/2)*ω*r^N := by
    have hMass' : μ.real (ball z R) / R^N < (1+η/4)*ω := by
      simpa only [div_eq_mul_inv, zpow_neg, zpow_natCast, mul_comm] using hMass
    have hScale : (1+η/4)*ω*R^N = Q b * ω * r^N := by
      have hR' : R = (1+b)*r := by dsimp [r]; field_simp [show (1+b : ℝ) ≠ 0 by positivity]
      rw [hR',mul_pow]
      dsimp [Q]
      ring
    refine (measureReal_mono (closedBall_subset_ball hrR) measure_ball_lt_top.ne).trans_lt ?_
    exact ((div_lt_iff₀ (pow_pos hR N)).1 hMass').trans_le
      (hScale.trans_le (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hbQ.le hω.le) (pow_nonneg hr.le N)))
  let E := ball (0 : Vec D) 1 \ closedBall z r
  let a := (η/4)*ω*r^N
  have ha : 0 < a := mul_pos (mul_pos (by positivity) hω) (pow_pos hr N)
  have hE : IsOpen E := isOpen_ball.sdiff isClosed_closedBall
  have hESub : E ⊆ ball 0 1 := sdiff_subset
  have hModelAdd : μ.real (closedBall z r) + μ.real E = μ.real (ball 0 1) := by
    rw [← measureReal_union (disjoint_sdiff_right : Disjoint (closedBall z r) E) hE.measurableSet
      (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hrIn))
      (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hESub)), union_sdiff_self,
      union_eq_right.mpr hrIn]
  refine ⟨r, hr, hrIn, ?_⟩
  filter_upwards [hTotal a ha,hLower E hE hESub a ha] with i hi hEi
  have hActual : (ν i).real (ball z r) + (ν i).real E ≤ (ν i).real (ball 0 1) := by
    have hDisj : Disjoint (ball z r) E := disjoint_of_subset_left ball_subset_closedBall disjoint_sdiff_right
    have hSub : ball z r ∪ E ⊆ ball 0 1 := union_subset (ball_subset_closedBall.trans hrIn) hESub
    rw [← measureReal_union hDisj hE.measurableSet
      (ne_top_of_le_ne_top (hFin i) (measure_mono (ball_subset_closedBall.trans hrIn)))
      (ne_top_of_le_ne_top (hFin i) (measure_mono hESub))]
    exact measureReal_mono hSub (hFin i)
  have hSlack : 2*a = (η/2)*ω*r^N := by dsimp [a]; ring
  nlinarith only [hActual,hi,hEi,hModel,hModelAdd,hSlack]

/-- For a compact set of density-one points inside the model unit ball,
near-model total and complementary mass comparisons give one uniform
near-unit bound on a closed tube and all sufficiently small ball radii. -/
theorem exists_cthickening_eventually_real_ball_lt_of_complement_lower
    [IsLocallyFiniteMeasure μ] {K : Set (Vec D)}
    (hK : IsCompact K) (hKball : K ⊆ ball 0 1) (hDensity : ∀ z ∈ K, HasAreaDensity N μ z 1)
    (hFin : ∀ i, ν i (ball 0 1) ≠ ⊤)
    (hMono : ∀ i c, MonotoneOn (fun u : ℝ => u ^ (-(N : ℤ)) * (ν i).real (ball c u)) (Ioi 0))
    (hTotal : ∀ a > 0, ∀ᶠ i in ℱ, (ν i).real (ball 0 1) < μ.real (ball 0 1) + a)
    (hLower : ∀ E, IsOpen E → E ⊆ ball 0 1 → ∀ a > 0,
      ∀ᶠ i in ℱ, μ.real E - a < (ν i).real E) {η : ℝ} (hη : 0 < η) :
    ∃ (δ t₀ : ℝ), 0 < δ ∧ 0 < t₀ ∧ ∀ᶠ i in ℱ,
      ∀ c ∈ cthickening δ K, ∀ t : ℝ, 0 < t → t ≤ t₀ →
        (ν i).real (ball c t) < (1+η)*(volume : Measure (Vec N)).real (ball 0 1)*t^N := by
  let ω := (volume : Measure (Vec N)).real (ball 0 1)
  let Q (a : ℝ) := (1+η)*(1-a)^N
  have hQ : Continuous Q := by unfold Q; fun_prop
  have hQ₀ : 1+η/2 < Q 0 := by simp only [Q,sub_zero,one_pow,mul_one]; linarith only [hη]
  have hRange : ∀ᶠ a : ℝ in 𝓝[>] 0, a ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨a,ha,haQ⟩ := (hRange.and
    (hQ.continuousAt.continuousWithinAt.eventually (Ioi_mem_nhds hQ₀))).exists
  have hBudget (j : K) := exists_eventually_real_ball_lt_of_complement_lower hFin hTotal hLower
    (hKball j.property) (hDensity j j.property) (half_pos hη)
  choose s hs hInside hsMass using hBudget
  let U (j : K) := ball (j : Vec D) (a*s j)
  have hCover : K ⊆ ⋃ j, U j := fun c hc =>
    mem_iUnion.mpr ⟨⟨c,hc⟩,mem_ball_self (mul_pos ha.1 (hs ⟨c,hc⟩))⟩
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover U (fun _ => isOpen_ball) hCover
  obtain ⟨δ,hδ,hTube⟩ := hK.exists_cthickening_subset_open
    (isOpen_biUnion (fun j _ => (isOpen_ball : IsOpen (U j)))) hF
  let R (j : K) := (1-a)*s j
  have hR (j : K) : 0 < R j := mul_pos (sub_pos.mpr ha.2) (hs j)
  have hCommon : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ j ∈ F, u < R j :=
    (eventually_all_finset F).mpr fun j _ => nhdsWithin_le_nhds (Iio_mem_nhds (hR j))
  have hPos : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u := self_mem_nhdsWithin
  obtain ⟨t₀,ht₀,hRadius⟩ := (hPos.and hCommon).exists
  refine ⟨δ,t₀,hδ,ht₀,?_⟩
  filter_upwards [(eventually_all_finset F).mpr fun j _ => hsMass j] with i hi c hc t ht htt₀
  obtain ⟨j,hj,hjc⟩ := mem_iUnion₂.mp (hTube hc)
  have hSub : ball c (R j) ⊆ ball (j : Vec D) (s j) := by
    apply ball_subset_ball' (show R j + dist c j ≤ s j from ?_)
    have hDist : dist c j < a*s j := mem_ball.mp hjc
    dsimp [R]
    linarith only [hDist]
  have hFinit : ν i (ball (j : Vec D) (s j)) ≠ ⊤ :=
    ne_top_of_le_ne_top (hFin i) (measure_mono (ball_subset_closedBall.trans (hInside j)))
  have hInflate : (1+η/2)*ω*(s j)^N ≤ (1+η)*ω*(R j)^N := calc
    _ = (1+η/2)*(ω*(s j)^N) := mul_assoc _ _ _
    _ ≤ Q a*(ω*(s j)^N) := mul_le_mul_of_nonneg_right haQ.le
      (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (hs j).le N))
    _ = (1+η)*ω*(R j)^N := by dsimp [Q,R]; rw [mul_pow]; ring
  exact real_ball_lt_of_normalizedMass_monotone_of_subset (hMono i c) hFinit hSub ht
    (htt₀.trans (hRadius j hj).le) ((hi j hj).trans_le hInflate)

end Schauder.Analyticity
