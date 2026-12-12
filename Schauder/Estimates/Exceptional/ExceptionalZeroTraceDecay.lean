import Schauder.Estimates.Exceptional.ExceptionalBlowupWitness
import Schauder.Estimates.Exceptional.ExceptionalBlowupEquation
import Schauder.Estimates.Exceptional.ExceptionalBlowupLocalData
import Schauder.Estimates.Exceptional.ExceptionalBlowupSubsequence
import Schauder.Estimates.Exceptional.ExceptionalRegularizationLimit
import Schauder.Estimates.Exceptional.ExceptionalAnnularCompactnessPoint
import Schauder.Estimates.Exceptional.ExceptionalLiouville

namespace Schauder

open Filter Metric Set
open scoped NNReal Topology

open private exceptionalBlowupMap_affine from Schauder.Estimates.Exceptional.ExceptionalBlowupEquation

/-- The zero-trace forcing case of the exceptional scalar value estimate.
The boundedness of the normalized solution is used in the rescaling argument. -/
theorem exists_exceptional_zero_trace_decay (n k : ℕ) (hk : 0 < k) {c : ℝ} (hc : 0 < c)
    {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q f : Point n → ℝ} {M : ℝ},
      ContDiffOn ℝ 2 q (cylinder n 1) →
      (∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ cylinder n 1, ‖q x‖ ≤ B) →
      (∀ x ∈ cylinder n 1, normalizedSuperlinearBase k q x + c * q x = f x) →
      (∀ x ∈ cylinder n 1, x.1 * ‖q x‖ ≤ M) →
      (∀ x ∈ cylinder n 1, ‖f x‖ ≤ M * x.1 ^ (α : ℝ)) →
      (∀ x ∈ cylinder n 1, ∀ y ∈ cylinder n 1, ‖f x - f y‖ ≤ M * jointDist x y ^ (α : ℝ)) →
      ∀ x ∈ cylinder n (7 / 8), ‖q x‖ ≤ C * M * x.1 ^ (α : ℝ) := by
  let D := (Point n → ℝ) × (Point n → ℝ) × ℝ
  let q : D → Point n → ℝ := Prod.fst
  let f (d : D) := d.2.1
  let M (d : D) := d.2.2
  let P (d : D) : Prop :=
    ContDiffOn ℝ 2 (q d) (cylinder n 1) ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ cylinder n 1, ‖q d x‖ ≤ B) ∧
    (∀ x ∈ cylinder n 1, normalizedSuperlinearBase k (q d) x + c * q d x = f d x) ∧
    (∀ x ∈ cylinder n 1, x.1 * ‖q d x‖ ≤ M d) ∧
    (∀ x ∈ cylinder n 1, ‖f d x‖ ≤ M d * x.1 ^ (α : ℝ)) ∧
    (∀ x ∈ cylinder n 1, ∀ y ∈ cylinder n 1, ‖f d x - f d y‖ ≤ M d * jointDist x y ^ (α : ℝ))
  have hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ d, P d → ∀ ε ∈ Ioo (0 : ℝ) 1,
      ∀ x ∈ cylinder n 1, exceptionalRegularizedWeight α ε x * ‖q d x‖ ≤ C * M d := by
    by_contra! hn
    obtain ⟨d, ε, p, hd, hε, hp, ha, hmax, hscale, hforce⟩ :=
      exists_exceptional_blowup_sequence (P := P) q M α.coe_nonneg (fun _ h => h.2.1)
        (fun _ h => h.2.2.2.1) (fun C hC => hn C hC.le)
    let Ω : Set (Point n) := Ioi 0 ×ˢ univ
    let a (j : ℕ) := ‖q (d j) (p j)‖
    let T (j : ℕ) := exceptionalBlowupMap (p j)
    let u (j : ℕ) (x : Point n) := q (d j) (T j x) / a j
    let g (j : ℕ) (x : Point n) := f (d j) (T j x) / a j
    have hΩ : IsOpen Ω := isOpen_Ioi.prod isOpen_univ
    have hpos (x : Point n) (hx : x ∈ Ω) : 0 < x.1 := hx.1
    have hCyl : IsOpen (cylinder n 1) := isOpen_Ioo.prod isOpen_ball
    have huAt (j : ℕ) (x : Point n) (hx : T j x ∈ cylinder n 1) : ContDiffAt ℝ 2 (u j) x := by
      have hQ : ContDiffAt ℝ 2 (q (d j)) (T j x) := (hd j).1.contDiffAt (hCyl.mem_nhds hx)
      have hT : ContDiffAt ℝ 2 (T j) x := by
        change ContDiffAt ℝ 2 (exceptionalBlowupMap (p j)) x
        rw [exceptionalBlowupMap_affine]
        exact (contDiff_const.add (contDiff_id.const_smul (p j).1)).contDiffAt
      exact (hQ.comp x hT).div_const _
    have huEq (j : ℕ) (x : Point n) (hx : T j x ∈ cylinder n 1) :
        normalizedSuperlinearBase k (u j) x + c * u j x = g j x :=
      exceptionalBlowup_normalized_equation (a j) ((hd j).1.contDiffAt (hCyl.mem_nhds hx)) c
        ((hd j).2.2.1 (T j x) hx)
    have hloc (x : Point n) (hx : x ∈ Ω) := exists_exceptional_blowup_local_bounds hp ha
      (fun j => (hε j).1) hmax hscale hforce (fun j => (hd j).2.2.2.2.1)
      (fun j => (hd j).2.2.2.2.2) x hx.1
    have hreg (x : Point n) (hx : x ∈ Ω) :
        ∃ U ∈ 𝓝 x, ∀ᶠ j in atTop, ∀ y ∈ U, ContDiffAt ℝ 2 (u j) y := by
      obtain ⟨_, _, hloc'⟩ := hloc x hx
      exact ⟨ball x (x.1 / 8), ball_mem_nhds _ (div_pos (hpos x hx) (by norm_num)),
        hloc'.mono fun j hj y hy => huAt j y (hj.1 hy)⟩
    have hEq (x : Point n) (hx : x ∈ Ω) : ∀ᶠ j in atTop,
        normalizedSuperlinearBase k (u j) x + c * u j x = g j x := by
      obtain ⟨_, _, hloc'⟩ := hloc x hx
      exact hloc'.mono fun j hj => huEq j x (hj.1 (mem_ball_self (div_pos (hpos x hx) (by norm_num))))
    have hg (x : Point n) (hx : x ∈ Ω) : Tendsto (fun j => g j x) atTop (𝓝 0) := by
      obtain ⟨_, _, hloc'⟩ := hloc x hx
      have hlim : Tendsto (fun j => (M (d j) * (p j).1 ^ (α : ℝ) / a j) * x.1 ^ (α : ℝ))
          atTop (𝓝 0) := by
        simpa only [zero_mul] using hforce.mul_const (x.1 ^ (α : ℝ))
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [hloc'] with j hj
      exact (exceptionalBlowup_source_bounds (ha j) (hp j).1.1 (hd j).2.2.2.2.1
        (hd j).2.2.2.2.2).1 x hx.1.le (hj.1 (mem_ball_self (div_pos (hpos x hx) (by norm_num))))
    have hjets (x : Point n) (hx : x ∈ Ω) : ∃ K : ℝ≥0, ∀ᶠ j in atTop,
        HolderBoundOn α (ball x (x.1 / 32)) (exceptionalBlowupJets (u j)) K := by
      obtain ⟨A, B, hloc'⟩ := hloc x hx
      obtain ⟨C, hC⟩ := exists_exceptional_annular_point_fderiv_estimate k n c hα hα₁ x hx.1
      refine ⟨C * (A + B), ?_⟩
      filter_upwards [hloc'] with j hj
      obtain ⟨h₀, h₁, h₂⟩ := hC (M := A) (G := B)
        (fun y hy => (huAt j y (hj.1 hy)).contDiffWithinAt) hj.2.1 hj.2.2
        (fun y hy => huEq j y (hj.1 hy))
      refine ⟨?_, HolderOnWith.of_dist_le ?_⟩
      · intro y hy
        simp only [exceptionalBlowupJets, Prod.norm_def, max_le_iff]
        exact ⟨h₀.norm_le y hy, h₁.norm_le y hy, h₂.norm_le y hy⟩
      · intro y hy z hz
        simp only [exceptionalBlowupJets, Prod.dist_eq, max_le_iff]
        exact ⟨h₀.holder.dist_le hy hz, h₁.holder.dist_le hy hz, h₂.holder.dist_le hy hz⟩
    obtain ⟨φ, hφ, v, hv, hvc, hvEq⟩ := exists_exceptional_homogeneous_blowup_limit hΩ
      (show (0 : ℝ) < α by exact_mod_cast hα) u g hreg
      (fun x hx => by
        obtain ⟨C, hC⟩ := hjets x hx
        exact ⟨C, C.coe_nonneg, hC.mono fun _ hj => hj.norm_le x (mem_ball_self (div_pos (hpos x hx) (by norm_num)))⟩)
      (fun x hx => by
        obtain ⟨C, hC⟩ := hjets x hx
        exact ⟨x.1 / 32, C, div_pos (hpos x hx) (by norm_num), C.coe_nonneg,
          hC.mono fun _ hj y hy => hj.holder.dist_le (mem_ball_self (div_pos (hpos x hx) (by norm_num))) hy.1⟩)
      hEq hg
    have hlimBound (x : Point n) (hx : x ∈ Ω) : ‖v x‖ ≤ 2 * (max 1 x.1) ^ (α : ℝ) := by
      have hratio := (tendsto_exceptionalBlowup_boundary_ratio hp hscale x).comp hφ.tendsto_atTop
      have hpow := hratio.rpow_const (Or.inl one_ne_zero) (p := 1 + (α : ℝ))
      have hb : Tendsto (fun j => 2 * (exceptionalBoundaryDistance (p (φ j)) /
          exceptionalBoundaryDistance (T (φ j) x)) ^ (1 + (α : ℝ)) * (max 1 x.1) ^ (α : ℝ))
          atTop (𝓝 (2 * (max 1 x.1) ^ (α : ℝ))) := by
        simpa only [Function.comp_def, Real.one_rpow, mul_one] using
          (hpow.const_mul 2).mul_const ((max 1 x.1) ^ (α : ℝ))
      apply le_of_tendsto_of_tendsto (hv.tendsto_at hx).norm hb
      obtain ⟨_, _, hl⟩ := hloc x hx
      filter_upwards [hφ.tendsto_atTop.eventually hl] with j hj
      exact exceptionalBlowup_profile_bound α.coe_nonneg (hε (φ j)).1 (hp (φ j)) (ha (φ j)) (hmax (φ j))
        (hj.1 (mem_ball_self (div_pos (hpos x hx) (by norm_num))))
    have hzero := exceptional_liouville_of_strip_bounded hk hc hvc
      (fun r hr y => hvEq (r, y) ⟨hr, mem_univ _⟩) (by
        intro R hR
        refine ⟨⟨2 * (max 1 R) ^ (α : ℝ), by positivity⟩, ?_⟩
        intro r hr hrR y
        exact (hlimBound (r, y) ⟨hr, mem_univ _⟩).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
            (max_le_max_left 1 hrR.le) α.coe_nonneg) (by norm_num)))
    have hunit : (1, 0) ∈ Ω := ⟨by change (0 : ℝ) < 1; norm_num, mem_univ _⟩
    have hnorm (j : ℕ) : ‖u (φ j) (1, 0)‖ = 1 := by
      change ‖q (d (φ j)) (exceptionalBlowupMap (p (φ j)) (1, 0)) / a (φ j)‖ = 1
      rw [exceptionalBlowupMap_unit, norm_div, norm_norm]
      exact div_self (ha (φ j)).ne'
    have hnormlim := (hv.tendsto_at hunit).norm
    simp only [hnorm] at hnormlim
    have hone := tendsto_nhds_unique hnormlim tendsto_const_nhds
    exact zero_ne_one (by simpa only [hzero 1 one_pos 0, norm_zero] using hone)
  obtain ⟨C, hC, hbound⟩ := hbound
  let D₀ := ((1 / 8 : ℝ) ^ (1 + (α : ℝ)))⁻¹
  refine ⟨D₀ * C, by positivity, ?_⟩
  intro q₀ f₀ M₀ hq hqb heq hanchor hsize hholder x hx
  have hd : P (q₀, f₀, M₀) := ⟨hq, hqb, heq, hanchor, hsize, hholder⟩
  simpa only [mul_assoc] using exceptional_decay_of_regularized_bound α.coe_nonneg (hbound _ hd) x hx

end Schauder
