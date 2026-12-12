import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiRecovery
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Localizing smooth admissible Jacobi trials -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1}

private theorem contDiff_cutoff_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E} (hΩ : IsOpen Ω)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hK : tsupport φ ⊆ Ω)
    {a : E → F} (ha : ContDiffOn ℝ ∞ a Ω) : ContDiff ℝ ∞ (fun x => φ x • a x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ Ω
  · exact hφ.contDiffAt.smul (ha.contDiffAt (hΩ.mem_nhds hx))
  · apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hK h))] with y hy
    simp only [hy,Pi.zero_apply,zero_smul]

/-- A smooth high-mode trial on an open base set agrees near each point with a compact
Jacobi test supported in that set. The cutoff acts only in the base variables. -/
theorem exists_simonCompactJacobiTest_germ {Ω : Set (Point n)} (hΩ : IsOpen Ω)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ,Vec d)) (height : Point n → SmoothNormalSection A)
    (ha : ContDiffOn ℝ ∞ a Ω) (hb : ContDiffOn ℝ ∞ b Ω)
    (hH : ∀ i, ContDiffOn ℝ ∞ (fun z : Point n × Vec l => H z.1 (A.param i z.2))
      (Ω ×ˢ (A.param i).source))
    (hrep : ∀ q ∈ Ω, ∀ θ, ((height q).val θ).val = H q θ)
    (hhigh : ∀ q ∈ Ω, is_high_link_section A k (smoothLinkSobolev A hs 0 (height q)))
    {p : Point n} (hp : p ∈ Ω) :
    ∃ K : Set (Point n), IsCompact K ∧ K ⊆ Ω ∧
      ∃ u : SimonCompactJacobiTest A hs k K,
        u.translation =ᶠ[𝓝 p] a ∧ u.label =ᶠ[𝓝 p] b ∧ u.field =ᶠ[𝓝 p] H := by
  classical
  obtain ⟨r,hr,hrΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hp)
  obtain ⟨φ,hφ,_,hsupp,hone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) (isOpen_ball (x := p) (ε := r)) (isClosed_closedBall (x := p) (ε := r/2))
    (closedBall_subset_ball (half_lt_self hr))
  have hK : tsupport φ ⊆ Ω := by
    rw [tsupport, hsupp, closure_ball _ hr.ne']
    exact hrΩ
  have hcK : IsCompact (tsupport φ) := by
    rw [tsupport, hsupp, closure_ball _ hr.ne']
    exact isCompact_closedBall _ _
  have hnear : φ =ᶠ[𝓝 p] 1 := by
    filter_upwards [ball_mem_nhds p (half_pos hr)] with y hy
    exact (hone y).mp (ball_subset_closedBall hy)
  let h (q : Point n) := simonTestHeightCombination A (SimonCompactJacobiTest.zeroSection A)
    (height q) (φ q)
  have hval (q : Point n) (θ : Γ) : ((h q).val θ).val = φ q • H q θ := by
    change 0 + φ q • ((height q).val θ).val = _
    rw [zero_add]
    by_cases hq : q ∈ Ω
    · rw [hrep q hq]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hq (hK h)),zero_smul,zero_smul]
  let u : SimonCompactJacobiTest A hs k (tsupport φ) :=
    { translation := fun q => φ q • a q
      label := fun q => φ q • b q
      height := h
      smoothTranslation := contDiff_cutoff_smul hΩ hφ hK ha
      smoothLabel := contDiff_cutoff_smul hΩ hφ hK hb
      smoothHeight := fun i => by
        simp only [hval]
        intro z hz
        apply ContDiffAt.contDiffWithinAt
        by_cases hq : z.1 ∈ Ω
        · exact (hφ.contDiffAt.comp z contDiffAt_fst).smul ((hH i).contDiffAt
            ((hΩ.prod (A.param i).open_source).mem_nhds ⟨hq,hz.2⟩))
        · apply (contDiffAt_const (c := (0 : Vec d))).congr_of_eventuallyEq
          have he := notMem_tsupport_iff_eventuallyEq.mp (fun h => hq (hK h))
          filter_upwards [continuous_fst.continuousAt.tendsto he] with y hy
          change φ y.1 = 0 at hy
          simp only [hy,zero_smul]
      high := fun q => by
        by_cases hq : q ∈ Ω
        · exact simonTestHeightCombination_high A hs _ _ _ SimonCompactJacobiTest.zeroSection_high
            (hhigh q hq)
        · have he : h q = SimonCompactJacobiTest.zeroSection A := by
            apply Subtype.ext
            funext θ
            apply Subtype.ext
            rw [hval,image_eq_zero_of_notMem_tsupport (fun hx => hq (hK hx)),zero_smul]
            rfl
          rw [he]
          exact SimonCompactJacobiTest.zeroSection_high
      translationSupport := tsupport_smul_subset_left φ a
      labelSupport := tsupport_smul_subset_left φ b
      heightSupport := fun q hq θ => by rw [hval,image_eq_zero_of_notMem_tsupport hq,zero_smul] }
  refine ⟨_,hcK,hK,u,?_,?_,?_⟩
  · filter_upwards [hnear] with q hq
    change φ q • a q = a q
    rw [hq,Pi.one_apply,one_smul]
  · filter_upwards [hnear] with q hq
    change φ q • b q = b q
    rw [hq,Pi.one_apply,one_smul]
  · filter_upwards [hnear] with q hq
    ext θ : 1
    change ((h q).val θ).val = _
    rw [hval,hq,Pi.one_apply,one_smul]

end
end Schauder.Analyticity
