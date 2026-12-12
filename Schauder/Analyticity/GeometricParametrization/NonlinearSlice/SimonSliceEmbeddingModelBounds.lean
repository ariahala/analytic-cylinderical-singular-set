import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonFrozenTangentParameterJets
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonWitnessNormalizedSlice

/-! # Direction and normal transport in a small link chart

The errors in the direction and the polar transport vanish at the zero link
parameter. Smooth dependence on that parameter bounds their angular first
derivatives linearly in its size on fixed compact chart cores.
-/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped BigOperators ContDiff Topology

open private compact_parameter_spatialJet_bound from Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonFrozenTangentParameterJets

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Uniform value and derivative estimates for a chart error which vanishes
at parameter zero. The spatial slope is weighted by the parameter size. -/
structure ParameterChartErrorBounds (f : P → X → Y) (r : ℝ) (S : Set X) (K : ℝ) : Prop where
  smooth : ∀ b ∈ closedBall 0 r, ∀ x ∈ S, ContDiffAt ℝ ∞ (Function.uncurry f) (b,x)
  value : ∀ b ∈ closedBall 0 r, ∀ x ∈ S, ‖f b x‖ ≤ K*‖b‖
  angular : ∀ b ∈ closedBall 0 r, ∀ x ∈ S, ‖fderiv ℝ (f b) x‖ ≤ K*‖b‖
  parameter : ∀ b ∈ closedBall 0 r, ∀ x ∈ S, ‖fderiv ℝ (fun a => f a x) b‖ ≤ K
  parameter_difference : ∀ b ∈ closedBall 0 r, ∀ b' ∈ closedBall 0 r, ∀ x ∈ S,
    ‖f b x - f b' x‖ ≤ K*‖b-b'‖

theorem ParameterChartErrorBounds.mono {f : P → X → Y} {r K K' : ℝ} {S : Set X}
    (h : ParameterChartErrorBounds f r S K) (hK : K ≤ K') :
    ParameterChartErrorBounds f r S K' :=
  ⟨h.smooth,fun b hb x hx => (h.value b hb x hx).trans
    (mul_le_mul_of_nonneg_right hK (norm_nonneg _)),
    fun b hb x hx => (h.angular b hb x hx).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _)),
    fun b hb x hx => (h.parameter b hb x hx).trans hK,
    fun b hb b' hb' x hx => (h.parameter_difference b hb b' hb' x hx).trans
      (mul_le_mul_of_nonneg_right hK (norm_nonneg _))⟩

/-- A chart error is jointly Lipschitz with the angular part of the estimate
proportional to the parameter size. -/
theorem ParameterChartErrorBounds.norm_sub_le {f : P → X → Y} {r K : ℝ} {S : Set X}
    (h : ParameterChartErrorBounds f r S K) (hS : Convex ℝ S)
    {b b' : P} (hb : b ∈ closedBall 0 r) (hb' : b' ∈ closedBall 0 r)
    {x x' : X} (hx : x ∈ S) (hx' : x' ∈ S) :
    ‖f b x - f b' x'‖ ≤ K*(‖b-b'‖ + ‖b‖*‖x-x'‖) := by
  have hs (z) (hz : z ∈ S) : DifferentiableAt ℝ (f b) z :=
    ((h.smooth b hb z hz).comp z (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have ha := hS.norm_image_sub_le_of_norm_fderiv_le hs (h.angular b hb) hx' hx
  exact (norm_sub_le_norm_sub_add_norm_sub (f b x) (f b x') (f b' x')).trans
    ((add_le_add ha (h.parameter_difference b hb b' hb' x' hx')).trans_eq (by ring))

private theorem exists_parameterChartErrorBounds [ProperSpace P] {r : ℝ} (hr : 0 < r)
    {S : Set X} (hS : IsCompact S) (f : P → X → Y) (h0 : f 0 = 0)
    (hs : ∀ b ∈ closedBall 0 r, ∀ x ∈ S, ContDiffAt ℝ ∞ (Function.uncurry f) (b,x)) :
    ∃ K ≥ 0, ParameterChartErrorBounds f (r/2) S K := by
  obtain ⟨K₀,hK₀,h₀⟩ := compact_parameter_spatialJet_bound hS r f 0 hs
  obtain ⟨K₁,_,h₁⟩ := compact_parameter_spatialJet_bound hS r f 1 hs
  let K := max K₀ K₁
  have h0r : (0 : P) ∈ closedBall 0 r := mem_closedBall_self hr.le
  have hsub : closedBall (0 : P) (r/2) ⊆ closedBall 0 r := closedBall_subset_closedBall (by linarith only [hr])
  have hLip (b : P) (hb : b ∈ closedBall 0 r) (b' : P) (hb' : b' ∈ closedBall 0 r)
      (x : X) (hx : x ∈ S) : ‖f b x-f b' x‖ ≤ K*‖b-b'‖ := by
    have he : ‖iteratedFDeriv ℝ 0 (f b) x - iteratedFDeriv ℝ 0 (f b') x‖ = ‖f b x - f b' x‖ := by
      rw [iteratedFDeriv_zero_eq_comp,iteratedFDeriv_zero_eq_comp]
      simp only [Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map]
    exact he ▸ (h₀ b hb b' hb' x hx).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
  refine ⟨K,hK₀.trans (le_max_left ..),fun b hb => hs b (hsub hb),?_,?_,?_,
    fun b hb b' hb' => hLip b (hsub hb) b' (hsub hb')⟩
  · intro b hb x hx
    simpa only [h0,Pi.zero_apply,sub_zero] using hLip b (hsub hb) 0 h0r x hx
  · intro b hb x hx
    have h := h₁ b (hsub hb) 0 h0r x hx
    rw [h0,iteratedFDeriv_zero,Pi.zero_apply,sub_zero,sub_zero,norm_iteratedFDeriv_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
  · intro b hb x hx
    apply norm_fderiv_le_of_lip' ℝ (hK₀.trans (le_max_left ..))
    have hb' : b ∈ ball (0 : P) r := mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hb).trans_lt (by linarith only [hr]))
    filter_upwards [isOpen_ball.mem_nhds hb'] with b' hb''
    exact hLip b' (ball_subset_closedBall hb'') b (hsub hb) x hx

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- Error of the actual deformed link direction in an original angular chart. -/
noncomputable def sliceEmbeddingDirectionError (A : LinkAtlas l Γ)
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ) (i : Fin A.count)
    (b : ↥(linkDegreeOneSubspace A k)) (x : Vec l) : Vec d :=
  linkDirection (v b) (A.param i x) - (A.param i x).val

/-- Error of the ambient polar normal transport relative to its value at
the reference link. -/
noncomputable def sliceEmbeddingTransportError (A : LinkAtlas l Γ)
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ) (i : Fin A.count)
    (b : ↥(linkDegreeOneSubspace A k)) (x : Vec l) : Vec d →L[ℝ] Vec d :=
  linkPolarNormalTransportAt (v b) (A.param i x) - 1

/-- Dimensionless estimates for the two fields in the physical reconstruction,
uniformly on the doubled angular chart cores. -/
structure SimonSliceEmbeddingModelBounds (C : AnnularChartCover A)
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ) (r K : ℝ) : Prop where
  direction : ∀ i, ParameterChartErrorBounds (sliceEmbeddingDirectionError A v (C.index i)) r
    (closedBall (C.center i) (2*C.radius i)) K
  transport : ∀ i, ParameterChartErrorBounds (sliceEmbeddingTransportError A v (C.index i)) r
    (closedBall (C.center i) (2*C.radius i)) K

set_option cleanup.letToHave false in
/-- The actual model supplies a common parameter radius and constant for the
direction, its angular first derivative, and the polar transport on every
angular chart. Both errors vanish at zero. -/
theorem HasSimonGaugeModelGeometry.exists_sliceEmbeddingModelBounds
    {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
    {U : Set ↥(linkDegreeOneSubspace A k)} {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}
    (hgeom : HasSimonGaugeModelGeometry A hsphere k n U v) (hU : IsOpen U) (h0 : 0 ∈ U)
    (hv : v 0 = 0) (C : AnnularChartCover A) :
    ∃ r > 0, r ≤ 1 ∧ closedBall 0 r ⊆ U ∧ ∃ K ≥ 1, SimonSliceEmbeddingModelBounds C v r K := by
  classical
  let B := ↥(linkDegreeOneSubspace A k)
  let _ : FiniteDimensional ℝ B := finiteDimensional_linkDegreeOneSubspace A hsphere k
  let _ : ProperSpace B := FiniteDimensional.proper ℝ B
  obtain ⟨D,parent,_,_,hDir,hTr,_⟩ := hgeom
  obtain ⟨r₀,hr₀,hrU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds h0)
  let r := min r₀ 1
  have hr : 0 < r := lt_min hr₀ zero_lt_one
  have hrU' : closedBall (0 : B) r ⊆ U := (closedBall_subset_closedBall (min_le_left ..)).trans hrU
  let S (i : Fin C.count) := closedBall (C.center i) (2*C.radius i)
  have hΘ (i : Fin C.count) : ∃ K ≥ 0, ParameterChartErrorBounds
      (sliceEmbeddingDirectionError A v (C.index i)) (r/2) (S i) K := by
    refine exists_parameterChartErrorBounds hr (isCompact_closedBall ..) _ ?_ ?_
    · funext x
      simp [sliceEmbeddingDirectionError,hv,linkDirection,hsphere]
    · intro b hb x hx
      have hsrc := (C.good i).2 hx
      have he := (hDir (C.index i)).contDiffAt ((hU.prod (A.param (C.index i)).open_source).mem_nhds
        (show (b,x) ∈ U ×ˢ (A.param (C.index i)).source from ⟨hrU' hb,hsrc⟩))
      have hx' := ((contDiffOn_infty.mpr (A.smooth_param (C.index i))).contDiffAt
        ((A.param (C.index i)).open_source.mem_nhds hsrc)).comp (b,x) contDiffAt_snd
      exact he.sub hx'
  have hT (i : Fin C.count) : ∃ K ≥ 0, ParameterChartErrorBounds
      (sliceEmbeddingTransportError A v (C.index i)) (r/2) (S i) K := by
    refine exists_parameterChartErrorBounds hr (isCompact_closedBall ..) _ ?_ ?_
    · funext x
      simp [sliceEmbeddingTransportError,hv,linkPolarNormalTransportAt_zero hsphere]
    · intro b hb x hx
      have he := (hTr (C.index i)).contDiffAt ((hU.prod (A.param (C.index i)).open_source).mem_nhds
        (show (b,x) ∈ U ×ˢ (A.param (C.index i)).source from ⟨hrU' hb,(C.good i).2 hx⟩))
      exact he.sub contDiffAt_const
  choose Kd hd hθ using hΘ
  choose Kt ht ht' using hT
  let K := 1 + ∑ i, (Kd i + Kt i)
  have hsum : 0 ≤ ∑ i, (Kd i + Kt i) := Finset.sum_nonneg (fun i _ => add_nonneg (hd i) (ht i))
  have hi (i : Fin C.count) : Kd i + Kt i ≤ K := (Finset.single_le_sum
    (fun j _ => add_nonneg (hd j) (ht j)) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have hrr : r/2 ≤ r := by linarith only [hr]
  refine ⟨r/2,half_pos hr,hrr.trans (min_le_right ..),(closedBall_subset_closedBall hrr).trans hrU',
    K,le_add_of_nonneg_right hsum,⟨fun i => (hθ i).mono
      ((le_add_of_nonneg_right (ht i)).trans (hi i)),fun i => (ht' i).mono
      ((le_add_of_nonneg_left (hd i)).trans (hi i))⟩⟩

end Schauder.Analyticity
