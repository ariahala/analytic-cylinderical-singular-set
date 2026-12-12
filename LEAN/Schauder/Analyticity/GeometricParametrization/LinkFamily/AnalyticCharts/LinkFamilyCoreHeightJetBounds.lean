import Schauder.Analyticity.GeometricParametrization.SimonInput.AnnularComparison
import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Transfer of order-two height bounds from a chart core cover -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem exists_chart_transition_iteratedFDeriv_bound (A : LinkAtlas l Γ)
    (i j : Fin A.count) {K L : Set (Vec l)} (hK : IsCompact K) (hL : IsCompact L)
    (hKi : K ⊆ (A.param i).source) (hLj : L ⊆ (A.param j).source) (m : Fin 3) :
    ∃ B : ℝ, ∀ {p q : Vec l}, p ∈ K → q ∈ L → (A.param j) q = (A.param i) p →
      ‖iteratedFDeriv ℝ (m : ℕ) (fun z => (A.param j).symm ((A.param i) z)) p‖ ≤ B := by
  let x := A.param i
  let y := A.param j
  let S := K ∩ x ⁻¹' (y '' L)
  let τ := fun z => y.symm (x z)
  have hImage : IsCompact (y '' L) := hL.image_of_continuousOn (y.continuousOn.mono hLj)
  have hClosed : IsClosed S :=
    (x.continuousOn.mono hKi).preimage_isClosed_of_isClosed hK.isClosed hImage.isClosed
  have hS : IsCompact S := hK.of_isClosed_subset hClosed inter_subset_left
  have hCont : ContinuousOn (iteratedFDeriv ℝ (m : ℕ) τ) S := by
    intro p hp
    obtain ⟨q, hq, hpq⟩ := hp.2
    have ht : x p ∈ y.target := hpq ▸ y.map_source (hLj hq)
    have hτ : ContDiffAt ℝ (m : ℕ) τ p := A.contDiffAt_transition (hKi hp.1) ht (m : ℕ)
    exact (hτ.continuousAt_iteratedFDeriv le_rfl).continuousWithinAt
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hCont
  exact ⟨B, fun hp hq he => hB _ ⟨hp, ⟨_, hq, he⟩⟩⟩

/-- Bounds for the first three jets on the compact chart cores control the
same jets on a finite family of compact subcharts. The uniform factor uses only
the atlas, the finite cover, and the compact subcharts. Height values are taken
in the common ambient space. -/
theorem AnnularChartCover.exists_c2_jet_bound_of_core_jet_bound
    {A : LinkAtlas l Γ} (C : AnnularChartCover A)
    (K : Fin C.count → Set (Vec l)) (hK : ∀ j, IsCompact (K j))
    (hKsource : ∀ j, K j ⊆ (A.param (C.index j)).source) :
    ∃ L : ℝ, 0 < L ∧ ∀ (v : NormalSection Γ),
      (∀ i, ContDiffOn ℝ 2 (fun p => (v (A.param i p)).val) (A.param i).source) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ (k : Fin C.count) (m : Fin 3), ∀ p ∈ closedBall (C.center k) (C.radius k),
        ‖iteratedFDeriv ℝ (m : ℕ) (fun z => (v (A.param (C.index k) z)).val) p‖ ≤ M) →
      ∀ (j : Fin C.count) (m : Fin 3), ∀ p ∈ K j,
        ‖iteratedFDeriv ℝ (m : ℕ) (fun z => (v (A.param (C.index j) z)).val) p‖ ≤ L * M := by
  let S (j : Fin C.count) := closedBall (C.center j) (C.radius j)
  have hsourceS (j) : S j ⊆ (A.param (C.index j)).source :=
    (closedBall_subset_closedBall (by linarith only [(C.good j).1])).trans (C.good j).2
  have htrans (j k : Fin C.count) (m : Fin 3) :
      ∃ B : ℝ, ∀ {p q : Vec l}, p ∈ K j → q ∈ S k →
        (A.param (C.index k)) q = (A.param (C.index j)) p →
        ‖iteratedFDeriv ℝ (m : ℕ) (fun z => (A.param (C.index k)).symm ((A.param (C.index j)) z)) p‖ ≤ B :=
    exists_chart_transition_iteratedFDeriv_bound A (C.index j) (C.index k)
      (hK j) (isCompact_closedBall _ _) (hKsource j) (hsourceS k) m
  choose B hB using htrans
  obtain ⟨D, hD⟩ := Finite.bddAbove_range
    (fun z : Fin C.count × Fin C.count × Fin 3 => B z.1 z.2.1 z.2.2)
  let E : ℝ := max 1 D
  have hE : 1 ≤ E := le_max_left _ _
  have hE₀ : 0 ≤ E := zero_le_one.trans hE
  refine ⟨2 * E ^ 2, by positivity, ?_⟩
  intro v hv M hM hcore j m p hp
  let x := A.param (C.index j)
  obtain ⟨k, q, hq, hpoint⟩ := C.covers (x p)
  let y := A.param (C.index k)
  let τ := fun z => y.symm (x z)
  let O := x.source ∩ x ⁻¹' y.target
  have hp' : p ∈ x.source := hKsource j hp
  have hqS : q ∈ S k := ball_subset_closedBall hq
  have hq' : q ∈ y.source := hsourceS k hqS
  have htarget : x p ∈ y.target := hpoint ▸ y.map_source hq'
  have hpO : p ∈ O := ⟨hp', htarget⟩
  have hO : IsOpen O := x.isOpen_inter_preimage y.open_target
  have hτ : ContDiffOn ℝ 2 τ O := fun z hz =>
    (A.contDiffAt_transition hz.1 hz.2 2).contDiffWithinAt
  have hmaps : MapsTo τ O y.source := fun _ hz => y.map_target hz.2
  have hτp : τ p = q := by
    change y.symm (x p) = q
    rw [← hpoint, y.left_inv hq']
  let f := fun z => (v (x z)).val
  let g := fun z => (v (y z)).val
  have he : f =ᶠ[𝓝 p] g ∘ τ := by
    filter_upwards [x.continuousAt hp' (y.open_target.mem_nhds htarget)] with z hz
    change (v (x z)).val = (v (y (y.symm (x z)))).val
    rw [y.right_inv hz]
  have hm : (m : ℕ) ≤ 2 := by omega
  have houter (n : ℕ) (hn : n ≤ (m : ℕ)) :
      ‖iteratedFDerivWithin ℝ n g y.source (τ p)‖ ≤ M := by
    rw [iteratedFDerivWithin_of_isOpen n y.open_source (hmaps hpO), hτp]
    exact hcore k ⟨n, by omega⟩ q hqS
  have hinner (n : ℕ) (hn₀ : 1 ≤ n) (hn : n ≤ (m : ℕ)) :
      ‖iteratedFDerivWithin ℝ n τ O p‖ ≤ E ^ n := by
    rw [iteratedFDerivWithin_of_isOpen n hO hpO]
    let a : Fin 3 := ⟨n, by omega⟩
    calc
      _ ≤ B j k a := hB j k a hp hqS hpoint
      _ ≤ D := hD (mem_range_self (j, k, a))
      _ ≤ E := le_max_right _ _
      _ ≤ E ^ n := le_self_pow₀ hE (by omega)
  have hcomp := norm_iteratedFDerivWithin_comp_le (n := (m : ℕ)) (N := (2 : ℕ∞ω))
    (hv (C.index k)) hτ (by exact_mod_cast hm) y.open_source.uniqueDiffOn hO.uniqueDiffOn
    hmaps hpO houter hinner
  have hfactorial : ((m : ℕ).factorial : ℝ) ≤ 2 := by
    exact_mod_cast (Nat.factorial_le hm).trans (show (2 : ℕ).factorial ≤ 2 by decide)
  change ‖iteratedFDeriv ℝ (m : ℕ) f p‖ ≤ _
  rw [(he.iteratedFDeriv ℝ (m : ℕ)).eq_of_nhds, ← iteratedFDerivWithin_of_isOpen _ hO hpO]
  calc
    _ ≤ ((m : ℕ).factorial : ℝ) * M * E ^ (m : ℕ) := hcomp
    _ ≤ 2 * M * E ^ 2 := mul_le_mul (mul_le_mul_of_nonneg_right hfactorial hM)
      (pow_le_pow_right₀ hE hm) (pow_nonneg hE₀ _) (by positivity)
    _ = _ := by ring

end Schauder.Analyticity
