import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Perfect
import Schauder.Geometry.Link.Spectral.LinkFiniteSmoothEigenmodes
import Schauder.Geometry.Link.Spectral.LinkNormalChartBumps
import Schauder.Geometry.Link.Spectral.LinkTranslationKernel

/-! The order-zero normal Sobolev space has arbitrarily large independent families
coming from localized smooth normal fields in a single link chart. -/

namespace Schauder

open Metric

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem linearIndependent_smoothLinkSobolev_zero_of_point_tests
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {n : ℕ}
    (W : Fin n → SmoothNormalSection A) (x : Fin n → Γ)
    (hdiag : ∀ i, ((W i).val (x i)).val ≠ 0)
    (hoff : ∀ i j, j ≠ i → ((W j).val (x i)).val = 0) :
    LinearIndependent ℝ (fun i => smoothLinkSobolev A hsphere 0 (W i)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hzero : smoothLinkSobolev A hsphere 0 (finsetSmoothNormalSection A Finset.univ c W) = 0 :=
    (smoothLinkSobolev_finsetSmoothNormalSection A hsphere 0 Finset.univ c W).trans hc
  have hpoint := (smoothLinkSobolev_zero_eq_zero_iff A hsphere
    (finsetSmoothNormalSection A Finset.univ c W)).mp (congrArg Subtype.val hzero) (x i)
  rw [finsetSmoothNormalSection_apply, Finset.sum_eq_single i] at hpoint
  · exact (smul_eq_zero.mp hpoint).resolve_right (hdiag i)
  · intro j _ hji
    rw [hoff i j hji, smul_zero]
  · simp

private theorem exists_chart_points_with_separating_balls
    (A : LinkAtlas l Γ) (hl : 0 < l) (i : Fin A.count) (hsource : (A.param i).source.Nonempty)
    (n : ℕ) :
    ∃ (p : Fin n → Vec l) (r : Fin n → ℝ), (∀ j, p j ∈ (A.param i).source) ∧
      (∀ j, 0 < r j) ∧ (∀ j, closedBall (p j) (r j) ⊆ (A.param i).source) ∧
      (∀ j k, j ≠ k → p j ∉ closedBall (p k) (r k)) := by
  let _ : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  let _ : Nontrivial (Vec l) := inferInstance
  obtain ⟨q, hq⟩ := hsource
  have hinf : (A.param i).source.Infinite :=
    Set.Infinite.of_accPt ((A.param i).open_source.preperfect q hq)
  let e := hinf.natEmbedding
  let p (j : Fin n) : Vec l := (e j.val).val
  have hp (j : Fin n) : p j ∈ (A.param i).source := (e j.val).property
  have hp_inj : Function.Injective p := fun _ _ h =>
    Fin.ext (e.injective (Subtype.ext h))
  have hr (k : Fin n) : ∃ r : ℝ, 0 < r ∧
      closedBall (p k) r ⊆ (A.param i).source ∧
      (∀ j, j ≠ k → p j ∉ closedBall (p k) r) := by
    let others : Set (Vec l) := Set.range (fun j : {j : Fin n // j ≠ k} => p j)
    have hothers : IsClosed others := (Set.finite_range _).isClosed
    have hu := (A.param i).open_source.sdiff hothers
    have hk : p k ∈ (A.param i).source \ others := by
      refine ⟨hp k, ?_⟩
      rintro ⟨j, hj⟩
      exact j.property (hp_inj hj)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hu _ hk
    have hsub := (closedBall_subset_ball (half_lt_self hε)).trans hball
    refine ⟨ε / 2, half_pos hε, fun _ h => (hsub h).1, ?_⟩
    exact fun j hj h => (hsub h).2 ⟨⟨j, hj⟩, rfl⟩
  choose r hrpos hrsource hravoid using hr
  exact ⟨p, r, hp, hrpos, hrsource, fun j k hjk => hravoid k j hjk⟩

/-- A nonempty link of positive dimension and positive spherical normal codimension
has infinite-dimensional order-zero normal Sobolev space. -/
theorem LinkAtlas.infiniteDimensional_linkSobolev_zero (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hl : 0 < l) (hcodim : l + 1 < d)
    (hne : Nonempty Γ) :
    ¬ FiniteDimensional ℝ (LinkSobolev A 0) := by
  intro hfinite
  let _ : FiniteDimensional ℝ (LinkSobolev A 0) := hfinite
  let n := Module.finrank ℝ (LinkSobolev A 0) + 1
  obtain ⟨θ⟩ := hne
  obtain ⟨i, hi⟩ := A.covers θ
  obtain ⟨p, r, hp, hr, hball, hsep⟩ := exists_chart_points_with_separating_balls
    A hl i ⟨(A.param i).symm θ, (A.param i).map_target hi⟩ n
  have hsection (j : Fin n) := A.exists_smoothNormalSection_chart_bump hsphere hcodim i (hr j) (hball j)
  choose W hdiag hvanish using hsection
  have hoff (j k : Fin n) (hkj : k ≠ j) : ((W k).val (A.param i (p j))).val = 0 := by
    apply hvanish
    rintro ⟨z, hz, heq⟩
    have hpz := (A.param i).injOn (hball k hz) (hp j) heq
    exact hsep j k (Ne.symm hkj) (hpz ▸ hz)
  have hind := linearIndependent_smoothLinkSobolev_zero_of_point_tests
    A hsphere W (fun j => A.param i (p j)) hdiag hoff
  have hcard := hind.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  exact (Nat.not_succ_le_self _) hcard

end Schauder
