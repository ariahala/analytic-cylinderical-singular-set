import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeLocalDerivative
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceIntersectionSmoothMatching

/-! Uniform comparison of the physical normal derivative with the model trial derivative. -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 90000 in
/-- On the compact physical core, the derivative of the uniquely matched normal
field differs from the model trial derivative by a prescribed tolerance.
One trial and chartwise graph threshold works throughout the core, and
the physical uniqueness radius stays within the prescribed bound. -/
theorem exists_uniform_unitAnnulusPhysicalIntersection_normalDerivative_close_within_radius
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (rMin rMax baseRadius : ℝ) (hrMin : 0 < rMin)
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    {U : Set B} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hΘ : ∀ i : Fin A.count,
      ContDiffOn ℝ ∞ (unitAnnulusAngularChartField A i Θ)
        (U ×ˢ (A.param i).source))
    (hT : ∀ i : Fin A.count,
      ContDiffOn ℝ ∞ (unitAnnulusAngularChartField A i T)
        (U ×ˢ (A.param i).source))
    (hModel : ∀ θ : Γ, Θ (0, θ) = θ.val ∧ T (0, θ) = 1)
    (hVelocity : ∀ (i : Fin A.count) (p : Vec l), p ∈ (A.param i).source →
      ∀ b : B, (fderiv ℝ (unitAnnulusAngularChartField A i Θ) (0, p)) (b, 0) ∈
        sphericalNormalFiber Γ (A.param i p))
    (G : Fin C.count → Set (ℝ × Vec l × Vec n)) (hG : ∀ j, IsOpen (G j))
    (hCore : ∀ j, unitAnnulusClosedChartCore C j rMin rMax baseRadius ⊆ G j)
    (ζ : ℝ) (hζ : 0 < ζ) (ηmax : ℝ) (hηmax : 0 < ηmax) :
    let Trial := Vec d × B
    let K := unitAnnulusClosedPhysicalCore Γ n rMin rMax baseRadius
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ η ≤ ηmax ∧
      ∀ u : UnitAnnulusPhysicalBase Γ n → Vec d,
        (∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) u ε) →
        (∀ x ∈ K, ∀ t ∈ ball (0 : Trial) ε, ∃! z : UnitAnnulusPhysicalRoot Γ,
          z ∈ ball (unitAnnulusPhysicalModel x) η ∧ UnitAnnulusPhysicalIsRoot Θ T u t.1 t.2 x z) ∧
        ∀ r ∈ Icc rMin rMax, ∀ y ∈ closedBall (0 : Vec n) baseRadius,
          ∃ F : Trial × Γ → Vec d,
            (∀ t ∈ ball (0 : Trial) ε, ∀ θ : Γ,
              ∀ z ∈ ball (unitAnnulusPhysicalModel (r, θ, y)) η,
                UnitAnnulusPhysicalIsRoot Θ T u t.1 t.2 (r, θ, y) z → F (t, θ) = z.2.2) ∧
            (∀ t ∈ ball (0 : Trial) ε, ∀ θ : Γ, UnitAnnulusChartSmoothAt A F (t, θ)) ∧
            ∀ t ∈ ball (0 : Trial) ε, ∀ θ : Γ,
              ∃ (i : Fin A.count) (p : Vec l), p ∈ (A.param i).source ∧ A.param i p = θ ∧
                ‖fderiv ℝ (fun a : Trial => F (a, θ)) t -
                  unitAnnulusGaugeModelTrialNormalL A i (unitAnnulusAngularChartField A i Θ) (r, p)‖ ≤ ζ := by
  classical
  let Trial := Vec d × B
  let K := unitAnnulusClosedPhysicalCore Γ n rMin rMax baseRadius
  obtain ⟨εm, η, hεm, hη, hηmax', hMatching⟩ :=
    exists_uniform_unitAnnulusPhysicalIntersectionSmoothMatching_within_radius
      C hsphere rMin rMax baseRadius hrMin Θ T hU h0
      (fun j => hΘ (C.index j)) (fun j => hT (C.index j)) hModel G hG hCore ηmax hηmax
  have hLocal (x₀ : K) :
      ∃ (j : Fin C.count) (δ : ℝ) (V : Set (UnitAnnulusPhysicalBase Γ n)),
        0 < δ ∧ IsOpen V ∧ x₀.val ∈ V ∧ (∀ x ∈ V, x.2.1 ∈ (A.param (C.index j)).target) ∧
        ∀ u, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) u δ →
          ∀ x ∈ V, ∃ z : Trial → UnitAnnulusPhysicalRoot Γ,
            ∀ t ∈ ball (0 : Trial) δ,
              let p := (A.param (C.index j)).symm x.2.1
              z t ∈ ball (unitAnnulusPhysicalModel x) η ∧
                UnitAnnulusPhysicalIsRoot Θ T u t.1 t.2 x (z t) ∧
                ‖fderiv ℝ (fun a : Trial => (z a).2.2) t -
                  unitAnnulusGaugeModelTrialNormalL A (C.index j)
                    (unitAnnulusAngularChartField A (C.index j) Θ) (x.1, p)‖ ≤ ζ := by
    obtain ⟨j, p, hr, hp, hθ, hxG⟩ :=
      exists_chart_at_unitAnnulusClosedPhysicalCore C hrMin G hCore x₀.property
    obtain ⟨δ, hδ, V, hV, hCenter, hTarget, hBranch⟩ :=
      exists_local_unitAnnulusPhysicalIntersection_normalDerivative_close A hsphere (C.index j)
        p hp x₀.val.1 hr x₀.val.2.2 Θ T hU h0 (hΘ (C.index j)) (hT (C.index j))
        (hModel (A.param (C.index j) p)).1 (hModel (A.param (C.index j) p)).2
        (hVelocity (C.index j) p hp) (hG j) hxG hη hζ
    have hCenterEq : (x₀.val.1, A.param (C.index j) p, x₀.val.2.2) = x₀.val :=
      Prod.ext rfl (Prod.ext hθ rfl)
    exact ⟨j, δ, V, hδ, hV, hCenterEq ▸ hCenter, hTarget, hBranch⟩
  choose j δ V hδ hV hCenter hTarget hBranch using hLocal
  obtain ⟨εp, hεp, patches, hCover, hBound⟩ :=
    exists_indexed_finset_subcover_with_le (fun _ : Unit => K)
      (fun _ => isCompact_unitAnnulusClosedPhysicalCore A n rMin rMax baseRadius)
      (fun _ => V) (fun _ => hV) (fun _ => hCenter) (fun _ => δ) (fun _ => hδ)
  let ε := min εp εm
  have hε : 0 < ε := lt_min hεp hεm
  have hεm' : ε ≤ εm := min_le_right _ _
  have hTrialMatch : ball (0 : Trial) ε ⊆ ball 0 εm := ball_subset_ball hεm'
  have hδPatch {c : K} (hc : c ∈ patches ()) : ε ≤ δ c :=
    (min_le_left εp εm).trans (hBound () c hc)
  refine ⟨ε, η, hε, hη, hηmax', ?_⟩
  intro u hu
  obtain ⟨hRoot, hFields⟩ := hMatching u (fun j => (hu j).mono hεm')
  refine ⟨fun x hx t ht => hRoot x hx t (hTrialMatch ht), ?_⟩
  intro r hr y hy
  obtain ⟨F, hMatch, hSmooth⟩ := hFields r hr y hy
  refine ⟨F, fun t ht θ => hMatch t (hTrialMatch ht) θ,
    fun t ht θ => hSmooth t (hTrialMatch ht) θ, ?_⟩
  intro t ht θ
  let x : UnitAnnulusPhysicalBase Γ n := (r, θ, y)
  have hx : x ∈ K := ⟨hr, mem_univ θ, hy⟩
  have hxCover : x ∈ ⋃ c ∈ patches (), V c := hCover () hx
  obtain ⟨c, hc⟩ := mem_iUnion.mp hxCover
  obtain ⟨hcPatch, hxV⟩ := mem_iUnion.mp hc
  have hδc : ε ≤ δ c := hδPatch hcPatch
  have hTrialPatch : ball (0 : Trial) ε ⊆ ball 0 (δ c) := ball_subset_ball hδc
  obtain ⟨z, hZ⟩ := hBranch c u ((hu (j c)).mono hδc) x hxV
  let i := C.index (j c)
  let p := (A.param i).symm θ
  have hθ : θ ∈ (A.param i).target := hTarget c x hxV
  have hEq : (fun a : Trial => F (a, θ)) =ᶠ[𝓝 t] (fun a : Trial => (z a).2.2) := by
    filter_upwards [isOpen_ball.mem_nhds ht] with a ha
    obtain ⟨haBall, haRoot, _⟩ := hZ a (hTrialPatch ha)
    exact hMatch a (hTrialMatch ha) θ (z a) haBall haRoot
  refine ⟨i, p, (A.param i).map_target hθ, (A.param i).right_inv hθ, ?_⟩
  rw [hEq.fderiv_eq]
  exact (hZ t (hTrialPatch ht)).2.2

/-- On the compact physical core, the derivative of the uniquely matched normal
field differs from the model trial derivative by a prescribed tolerance.
One trial and chartwise graph threshold works throughout the core. -/
theorem exists_uniform_unitAnnulusPhysicalIntersection_normalDerivative_close
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (rMin rMax baseRadius : ℝ) (hrMin : 0 < rMin)
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    {U : Set B} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hΘ : ∀ i : Fin A.count,
      ContDiffOn ℝ ∞ (unitAnnulusAngularChartField A i Θ)
        (U ×ˢ (A.param i).source))
    (hT : ∀ i : Fin A.count,
      ContDiffOn ℝ ∞ (unitAnnulusAngularChartField A i T)
        (U ×ˢ (A.param i).source))
    (hModel : ∀ θ : Γ, Θ (0, θ) = θ.val ∧ T (0, θ) = 1)
    (hVelocity : ∀ (i : Fin A.count) (p : Vec l), p ∈ (A.param i).source →
      ∀ b : B, (fderiv ℝ (unitAnnulusAngularChartField A i Θ) (0, p)) (b, 0) ∈
        sphericalNormalFiber Γ (A.param i p))
    (G : Fin C.count → Set (ℝ × Vec l × Vec n)) (hG : ∀ j, IsOpen (G j))
    (hCore : ∀ j, unitAnnulusClosedChartCore C j rMin rMax baseRadius ⊆ G j)
    (ζ : ℝ) (hζ : 0 < ζ) :
    let Trial := Vec d × B
    let K := unitAnnulusClosedPhysicalCore Γ n rMin rMax baseRadius
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧
      ∀ u : UnitAnnulusPhysicalBase Γ n → Vec d,
        (∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) u ε) →
        (∀ x ∈ K, ∀ t ∈ ball (0 : Trial) ε, ∃! z : UnitAnnulusPhysicalRoot Γ,
          z ∈ ball (unitAnnulusPhysicalModel x) η ∧ UnitAnnulusPhysicalIsRoot Θ T u t.1 t.2 x z) ∧
        ∀ r ∈ Icc rMin rMax, ∀ y ∈ closedBall (0 : Vec n) baseRadius,
          ∃ F : Trial × Γ → Vec d,
            (∀ t ∈ ball (0 : Trial) ε, ∀ θ : Γ,
              ∀ z ∈ ball (unitAnnulusPhysicalModel (r, θ, y)) η,
                UnitAnnulusPhysicalIsRoot Θ T u t.1 t.2 (r, θ, y) z → F (t, θ) = z.2.2) ∧
            (∀ t ∈ ball (0 : Trial) ε, ∀ θ : Γ, UnitAnnulusChartSmoothAt A F (t, θ)) ∧
            ∀ t ∈ ball (0 : Trial) ε, ∀ θ : Γ,
              ∃ (i : Fin A.count) (p : Vec l), p ∈ (A.param i).source ∧ A.param i p = θ ∧
                ‖fderiv ℝ (fun a : Trial => F (a, θ)) t -
                  unitAnnulusGaugeModelTrialNormalL A i (unitAnnulusAngularChartField A i Θ) (r, p)‖ ≤ ζ := by
  obtain ⟨ε, η, hε, hη, _, hDerivative⟩ :=
    exists_uniform_unitAnnulusPhysicalIntersection_normalDerivative_close_within_radius
      C hsphere rMin rMax baseRadius hrMin Θ T hU h0 hΘ hT hModel hVelocity G hG hCore
      ζ hζ 1 zero_lt_one
  exact ⟨ε, η, hε, hη, hDerivative⟩

end Schauder.Analyticity
