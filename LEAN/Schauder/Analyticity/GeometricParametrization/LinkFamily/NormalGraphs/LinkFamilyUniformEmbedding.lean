import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Separation.Hausdorff
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraph
import Mathlib.Tactic.Linarith

/-! From uniformly stable local injectivity to embeddings of a compact space. -/

namespace Schauder.Analyticity

open Filter Set
open scoped Topology

variable {X Y ι : Type*} [TopologicalSpace X] [CompactSpace X] [MetricSpace Y]

/-- Maps converging uniformly to a continuous injection are eventually injective
when each point has a fixed neighborhood on which the maps are eventually injective. -/
theorem eventually_injective_of_tendstoUniformly_of_locally_injOn
    {e : X → Y} {F : ι → X → Y} {p : Filter ι}
    (he : Continuous e) (hEinj : Function.Injective e) (hF : TendstoUniformly F e p)
    (hLocal : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ᶠ i in p, InjOn (F i) U) :
    ∀ᶠ i in p, Function.Injective (F i) := by
  have hFirst : Continuous (fun w : X × X => e w.1) := he.comp continuous_fst
  have hSecond : Continuous (fun w : X × X => e w.2) := he.comp continuous_snd
  have hDist : Continuous (fun w : X × X => dist (e w.1) (e w.2)) := hFirst.dist hSecond
  have hPairs : ∀ q ∈ (univ : Set (X × X)), ∀ᶠ z : ι × (X × X) in p ×ˢ 𝓝 q,
      F z.1 z.2.1 = F z.1 z.2.2 → z.2.1 = z.2.2 := by
    rintro ⟨x, y⟩ _
    by_cases hxy : x = y
    · subst y
      obtain ⟨U, hU, hInjU⟩ := hLocal x
      have hU₁ : ∀ᶠ w : X × X in 𝓝 (x, x), w.1 ∈ U := continuousAt_fst.eventually_mem hU
      have hU₂ : ∀ᶠ w : X × X in 𝓝 (x, x), w.2 ∈ U := continuousAt_snd.eventually_mem hU
      exact (hInjU.prod_mk (hU₁.and hU₂)).mono fun _ h hEq => h.1 h.2.1 h.2.2 hEq
    · have hpos : 0 < dist (e x) (e y) := dist_pos.mpr (fun h => hxy (hEinj h))
      let δ := dist (e x) (e y) / 4
      have hδ : 0 < δ := by dsimp [δ]; linarith
      have hClose : ∀ᶠ i in p, ∀ w : X, dist (e w) (F i w) < δ :=
        (Metric.tendstoUniformly_iff.mp hF) δ hδ
      have hFar : ∀ᶠ w : X × X in 𝓝 (x, y), 2 * δ < dist (e w.1) (e w.2) := by
        apply (isOpen_lt continuous_const hDist).mem_nhds
        change 2 * δ < dist (e x) (e y)
        dsimp [δ]
        linarith
      refine (hClose.prod_mk hFar).mono fun z h hEq => ?_
      have hTriangle := dist_triangle (e z.2.1) (F z.1 z.2.1) (e z.2.2)
      rw [dist_comm (F z.1 z.2.1) (e z.2.2)] at hTriangle
      have hClose₁ := h.1 z.2.1
      have hClose₂ : dist (e z.2.2) (F z.1 z.2.1) < δ := by
        rw [hEq]
        exact h.1 z.2.2
      have hSum : dist (e z.2.1) (F z.1 z.2.1) + dist (e z.2.2) (F z.1 z.2.1) < 2 * δ := by
        rw [two_mul]
        exact add_lt_add hClose₁ hClose₂
      exact False.elim (not_lt_of_ge hTriangle (hSum.trans h.2))
  have hAll : ∀ᶠ z : ι × (X × X) in p ×ˢ 𝓝ˢ (univ : Set (X × X)),
      F z.1 z.2.1 = F z.1 z.2.2 → z.2.1 = z.2.2 :=
    isCompact_univ.mem_prod_nhdsSet_of_forall hPairs
  filter_upwards [hAll.curry] with i hi
  intro x y hEq
  exact hi.self_of_nhdsSet (x, y) (mem_univ _) hEq

/-- Continuous maps satisfying the local injectivity and uniform convergence
hypotheses are eventually embeddings of the compact source. -/
theorem eventually_isEmbedding_of_tendstoUniformly_of_locally_injOn
    {e : X → Y} {F : ι → X → Y} {p : Filter ι}
    (he : Continuous e) (hEinj : Function.Injective e) (hF : TendstoUniformly F e p)
    (hLocal : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ᶠ i in p, InjOn (F i) U)
    (hCont : ∀ᶠ i in p, Continuous (F i)) :
    ∀ᶠ i in p, Topology.IsEmbedding (F i) := by
  filter_upwards [eventually_injective_of_tendstoUniformly_of_locally_injOn he hEinj hF hLocal,
    hCont] with i hi hc
  exact (hc.isClosedEmbedding hi).isEmbedding

/-- Normalization moves a spherical graph point by at most twice its height
from its original position on the unit sphere. -/
theorem dist_linkDirection_le_two_mul_height {d : ℕ} {Γ : Set (Vec d)}
    (v : NormalSection Γ) (θ : Γ) (hθ : ‖θ.val‖ = 1) :
    dist (linkDirection v θ) θ.val ≤ 2 * ‖(v θ).val‖ := by
  let w := θ.val + (v θ).val
  let r := ‖w‖
  have hr : r ≠ 0 := by
    intro hz
    have h := linkDirection_mem_sphere v θ hθ
    rw [Metric.mem_sphere, dist_zero_right] at h
    change ‖(r⁻¹ : ℝ) • w‖ = 1 at h
    simp [hz] at h
  have hHeight : dist w θ.val = ‖(v θ).val‖ := by
    rw [dist_eq_norm]
    simp [w]
  have hReverse : |1 - r| ≤ ‖(v θ).val‖ := by
    simpa only [dist_zero_right, hθ, r, dist_comm θ.val w, hHeight] using
      abs_dist_sub_le θ.val w (0 : Vec d)
  have hNormalization : dist (linkDirection v θ) w = |1 - r| := by
    rw [dist_eq_norm]
    change ‖(r⁻¹ : ℝ) • w - w‖ = _
    calc
      _ = ‖(r⁻¹ - 1 : ℝ) • w‖ := by rw [sub_smul, one_smul]
      _ = |(r⁻¹ - 1) * r| := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg w)]
      _ = _ := by rw [sub_mul, inv_mul_cancel₀ hr, one_mul]
  calc
    _ ≤ dist (linkDirection v θ) w + dist w θ.val := dist_triangle _ _ _
    _ = |1 - r| + ‖(v θ).val‖ := by rw [hNormalization, hHeight]
    _ ≤ _ := by linarith

/-- Uniformly vanishing spherical graph heights yield uniform convergence of
the graph directions to the reference inclusion. -/
theorem tendstoUniformly_linkDirection_of_height {d : ℕ} {Γ : Set (Vec d)}
    {v : ι → NormalSection Γ} {p : Filter ι} (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hHeight : ∀ ε > (0 : ℝ), ∀ᶠ i in p, ∀ θ : Γ, ‖(v i θ).val‖ < ε) :
    TendstoUniformly (fun i θ => linkDirection (v i) θ) Subtype.val p := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hHeight (ε / 2) (by linarith)] with i hi
  intro θ
  rw [dist_comm]
  exact (dist_linkDirection_le_two_mul_height (v i) θ (hsphere θ)).trans_lt (by linarith [hi θ])

end Schauder.Analyticity
