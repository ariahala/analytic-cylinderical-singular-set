import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceGaugeComparisonAtlas

/-! # Uniform ordinary trial and base jets of the physical endpoint fields -/

namespace Schauder.Analyticity

open Metric Set Filter
open scoped ContDiff Topology

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
variable {C : AnnularChartCover A} {Θ : B × Γ → Vec d} {T : B × Γ → Vec d →L[ℝ] Vec d}
variable {G : Fin C.count → Set (ℝ × Vec l × Vec n)} {H : ℕ → ℝ}
variable {D : UnitAnnulusPhysicalComparisonAtlas C Θ T G H}

/-- A compact interior set for ordinary endpoint bounds. -/
noncomputable def unitAnnulusGaugeComparisonCore (δ : ℝ) : Set (UnitAnnulusGaugeParameters B d n) :=
  closedBall 0 (δ/2) ×ˢ (closedBall 0 (δ/2) ×ˢ (Icc (3/4) (3/2) ×ˢ closedBall 0 (1/2)))

omit [NormedSpace ℝ B] in
theorem isCompact_unitAnnulusGaugeComparisonCore [ProperSpace B] (δ : ℝ) :
    IsCompact (unitAnnulusGaugeComparisonCore (B := B) (d := d) (n := n) δ) :=
  (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_Icc.prod (isCompact_closedBall _ _)))

omit [NormedSpace ℝ B] in
theorem unitAnnulusGaugeComparisonCore_subset_interior {δ : ℝ} (hδ : 0 < δ) :
    unitAnnulusGaugeComparisonCore (B := B) (d := d) (n := n) δ ⊆ unitAnnulusGaugeInterior δ := by
  intro p hp
  exact ⟨closedBall_subset_ball (half_lt_self hδ) hp.1,
    closedBall_subset_ball (half_lt_self hδ) hp.2.1,
    ⟨lt_of_lt_of_le (by norm_num) hp.2.2.1.1,lt_of_le_of_lt hp.2.2.1.2 (by norm_num)⟩,
    closedBall_subset_ball (by norm_num) hp.2.2.2⟩

private theorem zero_height_chartSmall (j : Fin C.count) :
    UnitAnnulusHorizontalChartSmall A (C.index j) (G j)
      (0 : UnitAnnulusPhysicalBase Γ n → Vec d) D.threshold := by
  refine ⟨contDiffOn_const, fun w _ => ?_,fun w _ => ?_⟩
  · change ‖(0 : Vec d)‖ ≤ D.threshold
    simpa only [norm_zero] using D.threshold_pos.le
  · change ‖fderiv ℝ (fun _ : ℝ × Vec l × Vec n => (0 : Vec d)) w‖ ≤ _
    simp only [fderiv_fun_const,Pi.zero_apply,norm_zero]
    exact D.threshold_pos.le

private theorem zero_height_chart_jet (i : Fin A.count) (j : ℕ) (w : ℝ × Vec l × Vec n) :
    iteratedFDeriv ℝ j (unitAnnulusHorizontalChartField A i (0 : UnitAnnulusPhysicalBase Γ n → Vec d)) w = 0 := by
  change iteratedFDeriv ℝ j (fun _ : ℝ × Vec l × Vec n => (0 : Vec d)) w = 0
  rw [iteratedFDeriv_fun_zero]
  rfl

private theorem endpoint_normal_eq_of_height_eq
    {u₀ u₁ v₀ v₁ : UnitAnnulusPhysicalBase Γ n → Vec d} {a b t s : ℝ}
    (F : UnitAnnulusGaugeEndpointFields D u₀ u₁ a) (P : UnitAnnulusGaugeEndpointFields D v₀ v₁ b)
    (hu : ∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) u₀ D.threshold ∧
      UnitAnnulusHorizontalChartSmall A (C.index j) (G j) u₁ D.threshold)
    (ht : t ∈ Ioo (-1 : ℝ) 2) (hs : s ∈ Ioo (-1 : ℝ) 2)
    (hheight : (fun w => (1-t) • u₀ w + t • u₁ w) = (fun w => (1-s) • v₀ w + s • v₁ w))
    {x : UnitAnnulusGaugeParameters B d n} (hx : x ∈ unitAnnulusGaugeInterior D.threshold) (θ : Γ) :
    unitAnnulusRootNormalAt F.root t x θ = unitAnnulusRootNormalAt P.root s x θ := by
  let p : UnitAnnulusPhysicalBase Γ n := (x.2.2.1,θ,x.2.2.2)
  have hp : p ∈ unitAnnulusClosedPhysicalCore Γ n (1/2) 2 1 :=
    ⟨⟨hx.2.2.1.1.le,hx.2.2.1.2.le⟩,mem_univ _,ball_subset_closedBall hx.2.2.2⟩
  have h₁ := mem_ball_zero_iff.mp hx.1
  have h₂ := mem_ball_zero_iff.mp hx.2.1
  have hF := F.isRoot t ht p hp x.1 x.2.1 h₁ h₂
  have hP := P.isRoot s hs p hp x.1 x.2.1 h₁ h₂
  rw [← hheight] at hP
  exact congrArg (fun z : UnitAnnulusPhysicalRoot Γ => z.2.2)
    ((D.root u₀ u₁ hu t ht p hp x.1 x.2.1 h₁ h₂).unique hF hP)

set_option cleanup.letToHave false in
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 70000 in
/-- On every compact subdomain of admissible trials, the individual endpoint jets
have a uniform bound independent of the two input heights. The proof compares the
first height to the fixed zero-height model on the same physical atlas. -/
theorem UnitAnnulusPhysicalComparisonAtlas.exists_ordinaryEndpointJetBound
    (D : UnitAnnulusPhysicalComparisonAtlas C Θ T G H) (hH : ∀ j, 0 ≤ H j)
    {K : Set (UnitAnnulusGaugeParameters B d n)} (hK : IsCompact K)
    (hKS : K ⊆ unitAnnulusGaugeInterior D.threshold) :
    ∃ M : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧
      ∀ (h₀ h₁ : UnitAnnulusPhysicalBase Γ n → Vec d) (a : ℝ),
        (∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) h₀ D.threshold ∧
          UnitAnnulusHorizontalChartSmall A (C.index j) (G j) h₁ D.threshold) →
        (∀ j k w, w ∈ G j → ‖iteratedFDeriv ℝ k (unitAnnulusHorizontalChartField A (C.index j) h₀) w‖ ≤ H k) →
        (F : UnitAnnulusGaugeEndpointFields D h₀ h₁ a) → ∀ j x, x ∈ K → ∀ θ : Γ,
          ‖iteratedFDeriv ℝ j (fun p => unitAnnulusRootNormalAt F.root 0 p θ) x‖ ≤ M j ∧
          ‖iteratedFDeriv ℝ j (fun p => unitAnnulusRootNormalAt F.root 1 p θ) x‖ ≤ M j + D.bound j * a := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let O := (0 : UnitAnnulusPhysicalBase Γ n → Vec d)
  let S : Set (UnitAnnulusGaugeParameters B d n) := unitAnnulusGaugeInterior D.threshold
  have ht₀ : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by constructor <;> norm_num
  have ht₁ : (1 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by constructor <;> norm_num
  have hO (j : Fin C.count) := zero_height_chartSmall (D := D) j
  have hsame := D.compare O O (fun j => ⟨hO j,hO j⟩) (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    (fun j k w _ => by
      change ‖iteratedFDeriv ℝ k (unitAnnulusHorizontalChartField A (C.index j) 0) w‖ ≤ _ ∧ _
      rw [zero_height_chart_jet, norm_zero, sub_self, iteratedFDeriv_zero, Pi.zero_apply, norm_zero, mul_zero]
      exact ⟨hH k,le_rfl⟩)
  obtain ⟨Z⟩ := hsame.exists_gaugeEndpointFields
  have hBase (j : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ∀ θ : Γ,
      ‖iteratedFDeriv ℝ j (fun p => unitAnnulusRootNormalAt Z.root 0 p θ) x‖ ≤ M := by
    have hCont := (Z.continuousJets 0 ht₀ j).mono (prod_mono hKS (Subset.rfl : (univ : Set Γ) ⊆ univ))
    obtain ⟨R,hR⟩ := (hK.prod (isCompact_univ (X := Γ))).exists_bound_of_continuousOn hCont
    exact ⟨max 0 R,le_max_left _ _, fun x hx θ => (hR (x,θ) ⟨hx,mem_univ _⟩).trans (le_max_right _ _)⟩
  choose M hM hmodel using hBase
  refine ⟨fun j => D.bound j + M j, fun j => add_nonneg (D.bound_nonneg _) (hM _), ?_⟩
  intro h₀ h₁ a hsmall hJ F
  have haux := D.compare O h₀ (fun j => ⟨hO j,(hsmall j).1⟩) (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
    (fun j k w hw => by
      change ‖iteratedFDeriv ℝ k (unitAnnulusHorizontalChartField A (C.index j) 0) w‖ ≤ _ ∧ _
      rw [zero_height_chart_jet, norm_zero]
      refine ⟨hH k,?_⟩
      simpa only [O, show unitAnnulusHorizontalChartField A (C.index j) (0 : UnitAnnulusPhysicalBase Γ n → Vec d) = 0 from rfl,
        sub_zero,mul_one] using hJ j k w hw)
  obtain ⟨P⟩ := haux.exists_gaugeEndpointFields
  intro j x hx θ
  have hxS := hKS hx
  let J (g : UnitAnnulusGaugeParameters B d n → Vec d) := iteratedFDeriv ℝ j g x
  let z (p : UnitAnnulusGaugeParameters B d n) := unitAnnulusRootNormalAt Z.root 0 p θ
  let p₀ (p : UnitAnnulusGaugeParameters B d n) := unitAnnulusRootNormalAt P.root 0 p θ
  let p₁ (p : UnitAnnulusGaugeParameters B d n) := unitAnnulusRootNormalAt P.root 1 p θ
  let f₀ (p : UnitAnnulusGaugeParameters B d n) := unitAnnulusRootNormalAt F.root 0 p θ
  let f₁ (p : UnitAnnulusGaugeParameters B d n) := unitAnnulusRootNormalAt F.root 1 p θ
  have heq₀ : p₀ =ᶠ[𝓝 x] z := by
    filter_upwards [(isOpen_unitAnnulusGaugeInterior (B := B) (d := d) (n := n) D.threshold).mem_nhds hxS] with p hp
    exact endpoint_normal_eq_of_height_eq P Z (fun j => ⟨hO j,(hsmall j).1⟩) ht₀ ht₀ (by simp) hp θ
  have heq₁ : f₀ =ᶠ[𝓝 x] p₁ := by
    filter_upwards [(isOpen_unitAnnulusGaugeInterior (B := B) (d := d) (n := n) D.threshold).mem_nhds hxS] with p hp
    exact endpoint_normal_eq_of_height_eq F P hsmall ht₀ ht₁ (by simp) hp θ
  have sub_jet {g h : UnitAnnulusGaugeParameters B d n → Vec d}
      (hg : ContDiffAt ℝ ∞ g x) (hh : ContDiffAt ℝ ∞ h x) :
      J g = J (fun p => g p - h p) + J h := by
    change _ = iteratedFDeriv ℝ j (fun p => g p - h p) x + _
    rw [fun_iteratedFDeriv_sub_apply (hg.of_le (by simp)) (hh.of_le (by simp)), sub_add_cancel]
  have h₀ : ‖J f₀‖ ≤ D.bound j + M j := calc
    ‖J f₀‖ = ‖J p₁‖ := congrArg norm ((heq₁.iteratedFDeriv ℝ j).eq_of_nhds)
    _ = ‖J (fun p => p₁ p - p₀ p) + J p₀‖ := congrArg norm (sub_jet (P.smooth 1 ht₁ x hxS θ) (P.smooth 0 ht₀ x hxS θ))
    _ ≤ ‖J (fun p => p₁ p - p₀ p)‖ + ‖J p₀‖ := norm_add_le _ _
    _ ≤ D.bound j + M j := add_le_add (by simpa only [mul_one] using P.jet_sub_le j x hxS θ)
      (by rw [show J p₀ = J z from (heq₀.iteratedFDeriv ℝ j).eq_of_nhds]; exact hmodel j x hx θ)
  refine ⟨h₀,?_⟩
  change ‖J f₁‖ ≤ _
  rw [sub_jet (F.smooth 1 ht₁ x hxS θ) (F.smooth 0 ht₀ x hxS θ), add_comm (D.bound j + M j)]
  exact (norm_add_le _ _).trans (add_le_add (F.jet_sub_le j x hxS θ) h₀)

end Schauder.Analyticity
