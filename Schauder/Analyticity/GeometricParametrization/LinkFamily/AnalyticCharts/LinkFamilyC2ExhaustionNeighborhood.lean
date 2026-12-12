import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyC2MinimalGraphExhaustion

/-! # Shrinking an exhaustive parameter ball with a fixed competitor threshold -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped NNReal Topology

variable {d l : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

set_option cleanup.letToHave false in
set_option maxHeartbeats 3200000 in
/-- Any property holding near the reference parameter can be imposed on the
same ball that classifies every sufficiently small geometric competitor. The
new chart cores and threshold are chosen before the competitor. -/
theorem ExhaustsC2SmallMinimalLinkGraphs.exists_ball_with_property
    (C : AnnularChartCover A) {k : ℕ}
    {V : ↥(linkDegreeOneSubspace A k) → ↥(linkNormalHolderHeightSpace C α)}
    (hV : ExhaustsC2SmallMinimalLinkGraphs C V)
    (π : linkNormalHolderHeightSpace C α →L[ℝ] ↥(linkDegreeOneSubspace A k))
    (hπ : ∀ b, π (V b) = b)
    (bound : ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧ ∀ (v : NormalSection Γ) (η : ℝ),
      isC2MinimalLinkGraph A v → 0 < η → η < δ →
      (∀ (j : Fin C.count) (m : Fin 3), ∀ p ∈ closedBall (C.center j) (2 * C.radius j),
        ‖iteratedFDeriv ℝ (m : ℕ) (fun q => (v (A.param (C.index j) q)).val) p‖ < η) →
      ∃ W : linkNormalHolderHeightSpace C α, holderHeightSection C W = v ∧ ‖W‖ ≤ B * η)
    {P : ↥(linkDegreeOneSubspace A k) → Prop} (hP : ∀ᶠ b in 𝓝 0, P b) :
    ∃ (ρ : ℝ) (K : Fin A.count → Set (Vec l)) (η : ℝ), 0 < ρ ∧ 0 < η ∧
      AnalyticOnNhd ℝ V (ball 0 ρ) ∧
      (∀ b ∈ ball 0 ρ, isC2MinimalLinkGraph A (holderHeightSection C (V b)) ∧ P b) ∧
      (∀ i, IsCompact (K i) ∧ K i ⊆ (A.param i).source) ∧
      (∀ θ : Γ, ∃ i, θ ∈ (A.param i) '' interior (K i)) ∧
      ∀ v : NormalSection Γ, isC2MinimalLinkGraph A v →
        (∀ (i : Fin A.count) (m : ℕ), m ≤ 2 → ∀ p ∈ K i,
          ‖iteratedFDeriv ℝ m (fun q => (v (A.param i q)).val) p‖ < η) →
        ∃! b : ball (0 : ↥(linkDegreeOneSubspace A k)) ρ, holderHeightSection C (V b.val) = v := by
  obtain ⟨ρ₀, K₀, η₀, hρ₀, hη₀, hA, hmin, hK₀, hcover₀, hClass⟩ := hV
  obtain ⟨β, hβ, hPβ⟩ := Metric.eventually_nhds_iff_ball.mp hP
  let ρ := min ρ₀ β
  have hρ : 0 < ρ := lt_min hρ₀ hβ
  have hsub : ball (0 : ↥(linkDegreeOneSubspace A k)) ρ ⊆ ball 0 ρ₀ :=
    ball_subset_ball (min_le_left _ _)
  have hnear : ∀ᶠ W in 𝓝 (0 : linkNormalHolderHeightSpace C α), π W ∈ ball 0 ρ :=
    (π.continuous.tendsto' 0 0 π.map_zero).eventually (ball_mem_nhds 0 hρ)
  obtain ⟨r, hr, hPsmall⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  obtain ⟨B, δ, hB, hδ, hbound⟩ := bound
  obtain ⟨K₁, hK₁, _, hdoubled⟩ := C.exists_compact_cores_containing_doubled_balls
  let K (i : Fin A.count) := K₀ i ∪ K₁ i
  let η := min η₀ (min (δ / 2) (r / B / 2))
  have hη : 0 < η := lt_min hη₀ (lt_min (half_pos hδ) (half_pos (div_pos hr hB)))
  have hη₁ : η ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη₂ : η ≤ r / B / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hηr : B * η < r := by
    rw [mul_comm]
    exact (lt_div_iff₀ hB).mp (hη₂.trans_lt (half_lt_self (div_pos hr hB)))
  have hK (i : Fin A.count) : IsCompact (K i) ∧ K i ⊆ (A.param i).source :=
    ⟨(hK₀ i).1.union (hK₁ i).1, union_subset (hK₀ i).2 (hK₁ i).2⟩
  have hcover (θ : Γ) : ∃ i, θ ∈ (A.param i) '' interior (K i) := by
    obtain ⟨i, hi⟩ := hcover₀ θ
    exact ⟨i, image_mono (interior_mono (subset_union_left)) hi⟩
  have hFamily (b : ↥(linkDegreeOneSubspace A k)) (hb : b ∈ ball 0 ρ) :
      isC2MinimalLinkGraph A (holderHeightSection C (V b)) ∧ P b :=
    ⟨hmin b (hsub hb), hPβ b (ball_subset_ball (min_le_right _ _) hb)⟩
  refine ⟨ρ, K, η, hρ, hη, hA.mono hsub, hFamily, hK, hcover, ?_⟩
  intro v hv hjet
  obtain ⟨b₀, hb₀, huniq⟩ := hClass v hv fun i m hm p hp =>
    (hjet i m hm p (Or.inl hp)).trans_le (min_le_left _ _)
  obtain ⟨W, hW, hWnorm⟩ := hbound v η hv hη (hη₁.trans_lt (half_lt_self hδ))
    (fun j m p hp => hjet (C.index j) m (by omega) p (Or.inr (hdoubled j hp)))
  have hWr : W ∈ ball 0 r := by
    change dist W.val 0 < r
    rw [dist_zero_right]
    exact hWnorm.trans_lt hηr
  have hcompat : V b₀.val = W := holderHeightSection_injective C (hb₀.trans hW.symm)
  have hb₀coord : b₀.val = π W := (hπ b₀.val).symm.trans (congrArg π hcompat)
  have hb₀small : b₀.val ∈ ball 0 ρ := by
    rw [hb₀coord]
    exact hPsmall W hWr
  refine ⟨⟨b₀.val, hb₀small⟩, hb₀, fun b hb => Subtype.ext ?_⟩
  exact congrArg (fun c : ball (0 : ↥(linkDegreeOneSubspace A k)) ρ₀ => c.val)
    (huniq ⟨b.val, hsub b.property⟩ hb)

end Schauder.Analyticity
