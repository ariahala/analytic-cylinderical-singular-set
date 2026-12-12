import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeChartDerivative
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceIntersectionOverlap

/-! Match the physical roots with smooth local angular branches. -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

variable {l d n : ℕ} {Γ : Set (Vec d)}
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 70000 in
/-- If the physical normal field agrees with the local intersection branch,
it is jointly smooth in the trial parameters and in the local angular chart. -/
theorem unitAnnulusChartSmoothAt_of_matchedBranch
    (A : LinkAtlas l Γ) (i : Fin A.count) (p₀ : Vec l) (r : ℝ) (y : Vec n)
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    (u : UnitAnnulusPhysicalBase Γ n → Vec d)
    {ε η : ℝ} {V : Set (UnitAnnulusPhysicalBase Γ n)} (hV : IsOpen V)
    (hTarget : ∀ x ∈ V, x.2.1 ∈ (A.param i).target)
    (F : (Vec d × B) × Γ → Vec d)
    (g : UnitAnnulusSliceParameters B l d n → UnitAnnulusSliceUnknowns A i p₀)
    (hBranch : ∀ x ∈ V, ∀ (a : Vec d) (b : B), ‖a‖ < ε → ‖b‖ < ε →
      let p := (A.param i).symm x.2.1
      let e : UnitAnnulusSliceParameters B l d n := (a, (b, p), x.1, x.2.2)
      let z := unitAnnulusDecodeIntersectionRoot A i p₀ p (g e)
      ContDiffAt ℝ ∞
          (fun w : UnitAnnulusSliceParameters B l d n =>
            (unitAnnulusDecodeIntersectionRoot A i p₀ w.2.1.2 (g w)).2.2) e ∧
        z ∈ ball (unitAnnulusPhysicalModel x) η ∧ z.2.2 ∈ sphericalNormalFiber Γ x.2.1 ∧
        unitAnnulusPhysicalIntersectionResidual Θ T u a b x z = 0)
    (hMatch : ∀ (t : Vec d × B), t ∈ ball 0 ε → ∀ θ,
      ∀ z ∈ ball (unitAnnulusPhysicalModel (r, θ, y)) η,
        z.2.2 ∈ sphericalNormalFiber Γ θ →
        unitAnnulusPhysicalIntersectionResidual Θ T u t.1 t.2 (r, θ, y) z = 0 →
        F (t, θ) = z.2.2)
    {t : Vec d × B} {θ : Γ} (ht : t ∈ ball 0 ε) (hx : (r, θ, y) ∈ V) :
    UnitAnnulusChartSmoothAt A F (t, θ) := by
  let c := A.param i
  let p := c.symm θ
  let TrialChart := (Vec d × B) × Vec l
  let E := UnitAnnulusSliceParameters B l d n
  let params (w : TrialChart) : E := (w.1.1, (w.1.2, w.2), r, y)
  let normal (w : E) : Vec d := (unitAnnulusDecodeIntersectionRoot A i p₀ w.2.1.2 (g w)).2.2
  have hθ : θ ∈ c.target := hTarget (r, θ, y) hx
  have hp : p ∈ c.source := c.map_target hθ
  have hc : c p = θ := c.right_inv hθ
  have hsmall (s : Vec d × B) (hs : s ∈ ball 0 ε) : ‖s.1‖ < ε ∧ ‖s.2‖ < ε := by
    simpa only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] using hs
  have hnormal : ContDiffAt ℝ ∞ normal (params (t, p)) :=
    (hBranch (r, θ, y) hx t.1 t.2 (hsmall t ht).1 (hsmall t ht).2).1
  have hparams : ContDiffAt ℝ ∞ params (t, p) :=
    contDiffAt_fst.fst.prodMk ((contDiffAt_fst.snd.prodMk contDiffAt_snd).prodMk contDiffAt_const)
  have hdecoded : ContDiffAt ℝ ∞ (fun w : TrialChart => normal (params w)) (t, p) :=
    ContDiffAt.comp (g := normal) (f := params) (t, p) hnormal hparams
  refine ⟨i, p, hp, hc, hdecoded.congr_of_eventuallyEq ?_⟩
  have htrial : ∀ᶠ w : TrialChart in 𝓝 (t, p), w.1 ∈ ball 0 ε :=
    continuousAt_fst.eventually_mem (isOpen_ball.mem_nhds ht)
  have hsource : ∀ᶠ w : TrialChart in 𝓝 (t, p), w.2 ∈ c.source :=
    continuousAt_snd.eventually_mem (c.open_source.mem_nhds hp)
  have hcenter : (r, c p, y) ∈ V := by
    rw [hc]
    exact hx
  have hchart : ContinuousAt (fun w : TrialChart => c w.2) (t, p) :=
    ContinuousAt.comp (g := fun q : Vec l => c q) (f := fun w : TrialChart => w.2)
      (c.continuousAt hp) continuousAt_snd
  have hphysical : ∀ᶠ w : TrialChart in 𝓝 (t, p), (r, c w.2, y) ∈ V :=
    (continuousAt_const.prodMk (hchart.prodMk continuousAt_const)).eventually_mem (hV.mem_nhds hcenter)
  filter_upwards [htrial, hsource, hphysical] with w hw hq hVw
  obtain ⟨_, hz, hν, hres⟩ :=
    hBranch (r, c w.2, y) hVw w.1.1 w.1.2 (hsmall w.1 hw).1 (hsmall w.1 hw).2
  have hmatch := hMatch w.1 hw (c w.2) _ hz hν hres
  change F (w.1, c w.2) =
    (unitAnnulusDecodeIntersectionRoot A i p₀ (c.symm (c w.2))
      (g (w.1.1, (w.1.2, c.symm (c w.2)), r, y))).2.2 at hmatch
  simpa only [c.left_inv hq, normal, params] using hmatch

variable {A : LinkAtlas l Γ} [CompleteSpace B]

set_option maxHeartbeats 5900000 in
set_option synthInstance.maxHeartbeats 110000 in
/-- Uniform local branch matching on the compact core, with the physical
uniqueness radius bounded by a prescribed positive number. At fixed radius
and spine point the normal field is jointly smooth in the trial parameters
and in an angular chart near each point. -/
theorem exists_uniform_unitAnnulusPhysicalIntersectionSmoothMatching_within_radius
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (rMin rMax baseRadius : ℝ) (hrMin : 0 < rMin)
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    {U : Set B} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hΘ : ∀ j : Fin C.count,
      ContDiffOn ℝ ∞ (unitAnnulusAngularChartField A (C.index j) Θ)
        (U ×ˢ (A.param (C.index j)).source))
    (hT : ∀ j : Fin C.count,
      ContDiffOn ℝ ∞ (unitAnnulusAngularChartField A (C.index j) T)
        (U ×ˢ (A.param (C.index j)).source))
    (hModel : ∀ θ : Γ, Θ (0, θ) = θ.val ∧ T (0, θ) = 1)
    (G : Fin C.count → Set (ℝ × Vec l × Vec n)) (hG : ∀ j, IsOpen (G j))
    (hCore : ∀ j, unitAnnulusClosedChartCore C j rMin rMax baseRadius ⊆ G j)
    (ηmax : ℝ) (hηmax : 0 < ηmax) :
    let S := unitAnnulusClosedPhysicalCore Γ n rMin rMax baseRadius
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ η ≤ ηmax ∧
      ∀ u : UnitAnnulusPhysicalBase Γ n → Vec d,
        (∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) u ε) →
        (∀ x ∈ S, ∀ t ∈ ball (0 : Vec d × B) ε, ∃! z : UnitAnnulusPhysicalRoot Γ,
          z ∈ ball (unitAnnulusPhysicalModel x) η ∧ UnitAnnulusPhysicalIsRoot Θ T u t.1 t.2 x z) ∧
        ∀ r ∈ Icc rMin rMax, ∀ y ∈ closedBall (0 : Vec n) baseRadius,
          ∃ F : (Vec d × B) × Γ → Vec d,
            (∀ t ∈ ball (0 : Vec d × B) ε, ∀ θ : Γ,
              ∀ z ∈ ball (unitAnnulusPhysicalModel (r, θ, y)) η,
                UnitAnnulusPhysicalIsRoot Θ T u t.1 t.2 (r, θ, y) z → F (t, θ) = z.2.2) ∧
            ∀ t ∈ ball (0 : Vec d × B) ε, ∀ θ : Γ, UnitAnnulusChartSmoothAt A F (t, θ) := by
  classical
  let S := unitAnnulusClosedPhysicalCore Γ n rMin rMax baseRadius
  let E := UnitAnnulusSliceParameters B l d n
  obtain ⟨εu, ηu, hεu, hηu, hUnique⟩ :=
    exists_uniform_unitAnnulusPhysicalIntersectionUniqueness C hsphere rMin rMax baseRadius hrMin
      Θ T hU h0 hΘ hT hModel G hG hCore
  let η := min ηu ηmax
  have hη : 0 < η := lt_min hηu hηmax
  have hηBall (x : UnitAnnulusPhysicalBase Γ n) :
      ball (unitAnnulusPhysicalModel x) η ⊆ ball (unitAnnulusPhysicalModel x) ηu :=
    ball_subset_ball (min_le_left ηu ηmax)
  have hPatches (c : S) :
      ∃ (j : Fin C.count) (p₀ : Vec l) (δ : ℝ) (V : Set (UnitAnnulusPhysicalBase Γ n)),
        0 < δ ∧ IsOpen V ∧ c.val ∈ V ∧ (∀ x ∈ V, x.2.1 ∈ (A.param (C.index j)).target) ∧
        ∀ u, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) u δ →
          ∃ g : E → UnitAnnulusSliceUnknowns A (C.index j) p₀,
            ∀ x ∈ V, ∀ a b, ‖a‖ < δ → ‖b‖ < δ →
              let p := (A.param (C.index j)).symm x.2.1
              let e : E := (a, (b, p), x.1, x.2.2)
              let z := unitAnnulusDecodeIntersectionRoot A (C.index j) p₀ p (g e)
              ContDiffAt ℝ ∞ (fun w : E =>
                (unitAnnulusDecodeIntersectionRoot A (C.index j) p₀ w.2.1.2 (g w)).2.2) e ∧
              z ∈ ball (unitAnnulusPhysicalModel x) η ∧
              z.2.2 ∈ sphericalNormalFiber Γ x.2.1 ∧
              unitAnnulusPhysicalIntersectionResidual Θ T u a b x z = 0 := by
    obtain ⟨j, p, hr, hp, hθ, hcG⟩ :=
      exists_chart_at_unitAnnulusClosedPhysicalCore C hrMin G hCore c.property
    obtain ⟨δ, s, hδ, _, V, hV, hcV, hTarget, hSolve⟩ :=
      exists_local_unitAnnulusPhysicalIntersection_smooth A hsphere (C.index j) p hp c.val.1 hr
        c.val.2.2 Θ T hU h0 (hΘ j) (hT j)
        (hModel (A.param (C.index j) p)).1 (hModel (A.param (C.index j) p)).2
        (hG j) hcG η hη
    have hcEq : (c.val.1, A.param (C.index j) p, c.val.2.2) = c.val :=
      Prod.ext rfl (Prod.ext hθ rfl)
    refine ⟨j, p, δ, V, hδ, hV, hcEq ▸ hcV, hTarget, ?_⟩
    intro u hu
    obtain ⟨g, _, hg⟩ := hSolve u hu
    exact ⟨g, fun x hx a b ha hb => (hg x hx a b ha hb).2⟩
  choose j p δ V hδ hV hCenter hTarget hBranch using hPatches
  obtain ⟨εp, hεp, patches, hCover, hBound⟩ :=
    exists_indexed_finset_subcover_with_le (fun _ : Unit => S)
      (fun _ => isCompact_unitAnnulusClosedPhysicalCore A n rMin rMax baseRadius)
      (fun _ => V) (fun _ => hV) (fun _ => hCenter) (fun _ => δ) (fun _ => hδ)
  let ε := min εp εu
  have hε : 0 < ε := lt_min hεp hεu
  have hεu' : ε ≤ εu := min_le_right _ _
  have hδPatch {c : S} (hc : c ∈ patches ()) : ε ≤ δ c :=
    (min_le_left εp εu).trans (hBound () c hc)
  have hPick (x : UnitAnnulusPhysicalBase Γ n) (hx : x ∈ S) :
      ∃ c ∈ patches (), x ∈ V c := by
    obtain ⟨c, hc⟩ := mem_iUnion.mp (hCover () hx)
    obtain ⟨hcPatch, hxV⟩ := mem_iUnion.mp hc
    exact ⟨c, hcPatch, hxV⟩
  have hTrial {t : Vec d × B} (ht : t ∈ ball (0 : Vec d × B) ε) :
      ‖t.1‖ < ε ∧ ‖t.2‖ < ε := by
    simpa only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] using ht
  refine ⟨ε, η, hε, hη, min_le_right ηu ηmax, ?_⟩
  intro u hu
  have hRoots (x : UnitAnnulusPhysicalBase Γ n) (hx : x ∈ S)
      (t : Vec d × B) (ht : t ∈ ball (0 : Vec d × B) ε) :
      ∃! z : UnitAnnulusPhysicalRoot Γ, z ∈ ball (unitAnnulusPhysicalModel x) η ∧
        UnitAnnulusPhysicalIsRoot Θ T u t.1 t.2 x z := by
    obtain ⟨c, hc, hxV⟩ := hPick x hx
    have hcδ := hδPatch hc
    obtain ⟨g, hg⟩ := hBranch c u ((hu (j c)).mono hcδ)
    obtain ⟨_, hz, hn, hF⟩ := hg x hxV t.1 t.2
      ((hTrial ht).1.trans_le hcδ) ((hTrial ht).2.trans_le hcδ)
    refine ⟨_, ⟨hz, hn, hF⟩, ?_⟩
    intro z' hz'
    exact hUnique x hx u (fun i => (hu i).mono hεu') t.1 t.2
      ((hTrial ht).1.trans_le hεu') ((hTrial ht).2.trans_le hεu')
      z' (hηBall x hz'.1) _ (hηBall x hz) hz'.2 ⟨hn, hF⟩
  refine ⟨hRoots, ?_⟩
  intro r hr y hy
  have hCoreAt (θ : Γ) : (r, θ, y) ∈ S := ⟨hr, mem_univ θ, hy⟩
  let root (t : Vec d × B) (θ : Γ) : UnitAnnulusPhysicalRoot Γ :=
    if ht : t ∈ ball (0 : Vec d × B) ε then
      Classical.choose (hRoots (r, θ, y) (hCoreAt θ) t ht).exists
    else unitAnnulusPhysicalModel (r, θ, y)
  let F (z : (Vec d × B) × Γ) : Vec d := (root z.1 z.2).2.2
  have hMatch (t : Vec d × B) (ht : t ∈ ball (0 : Vec d × B) ε) (θ : Γ)
      (z : UnitAnnulusPhysicalRoot Γ) (hz : z ∈ ball (unitAnnulusPhysicalModel (r, θ, y)) η)
      (hZ : UnitAnnulusPhysicalIsRoot Θ T u t.1 t.2 (r, θ, y) z) :
      F (t, θ) = z.2.2 := by
    have hroot :
        root t θ ∈ ball (unitAnnulusPhysicalModel (r, θ, y)) η ∧
        UnitAnnulusPhysicalIsRoot Θ T u t.1 t.2 (r, θ, y) (root t θ) := by
      simpa only [root, dite_eq_left ht] using
        Classical.choose_spec (hRoots (r, θ, y) (hCoreAt θ) t ht).exists
    exact congrArg (fun w : UnitAnnulusPhysicalRoot Γ => w.2.2)
      ((hRoots (r, θ, y) (hCoreAt θ) t ht).unique hroot ⟨hz, hZ⟩)
  refine ⟨F, hMatch, ?_⟩
  intro t ht θ
  obtain ⟨c, hc, hθV⟩ := hPick (r, θ, y) (hCoreAt θ)
  have hcδ := hδPatch hc
  obtain ⟨g, hg⟩ := hBranch c u ((hu (j c)).mono hcδ)
  exact unitAnnulusChartSmoothAt_of_matchedBranch A (C.index (j c)) (p c) r y Θ T u
    (hV c) (hTarget c) F g
    (fun x hx a b ha hb => hg x hx a b (ha.trans_le hcδ) (hb.trans_le hcδ))
    (fun a ha angle z hz hn hZ => hMatch a ha angle z hz ⟨hn, hZ⟩) ht hθV

/-- Uniform local branch matching on the compact core. At fixed radius and
spine point the normal field of the unique physical roots is jointly smooth
in the trial parameters and in an angular chart near each point. -/
theorem exists_uniform_unitAnnulusPhysicalIntersectionSmoothMatching
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (rMin rMax baseRadius : ℝ) (hrMin : 0 < rMin)
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    {U : Set B} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hΘ : ∀ j : Fin C.count,
      ContDiffOn ℝ ∞ (unitAnnulusAngularChartField A (C.index j) Θ)
        (U ×ˢ (A.param (C.index j)).source))
    (hT : ∀ j : Fin C.count,
      ContDiffOn ℝ ∞ (unitAnnulusAngularChartField A (C.index j) T)
        (U ×ˢ (A.param (C.index j)).source))
    (hModel : ∀ θ : Γ, Θ (0, θ) = θ.val ∧ T (0, θ) = 1)
    (G : Fin C.count → Set (ℝ × Vec l × Vec n)) (hG : ∀ j, IsOpen (G j))
    (hCore : ∀ j, unitAnnulusClosedChartCore C j rMin rMax baseRadius ⊆ G j) :
    let S := unitAnnulusClosedPhysicalCore Γ n rMin rMax baseRadius
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧
      ∀ u : UnitAnnulusPhysicalBase Γ n → Vec d,
        (∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) u ε) →
        (∀ x ∈ S, ∀ t ∈ ball (0 : Vec d × B) ε, ∃! z : UnitAnnulusPhysicalRoot Γ,
          z ∈ ball (unitAnnulusPhysicalModel x) η ∧ UnitAnnulusPhysicalIsRoot Θ T u t.1 t.2 x z) ∧
        ∀ r ∈ Icc rMin rMax, ∀ y ∈ closedBall (0 : Vec n) baseRadius,
          ∃ F : (Vec d × B) × Γ → Vec d,
            (∀ t ∈ ball (0 : Vec d × B) ε, ∀ θ : Γ,
              ∀ z ∈ ball (unitAnnulusPhysicalModel (r, θ, y)) η,
                UnitAnnulusPhysicalIsRoot Θ T u t.1 t.2 (r, θ, y) z → F (t, θ) = z.2.2) ∧
            ∀ t ∈ ball (0 : Vec d × B) ε, ∀ θ : Γ, UnitAnnulusChartSmoothAt A F (t, θ) := by
  obtain ⟨ε, η, hε, hη, _, hMatch⟩ :=
    exists_uniform_unitAnnulusPhysicalIntersectionSmoothMatching_within_radius
      C hsphere rMin rMax baseRadius hrMin Θ T hU h0 hΘ hT hModel G hG hCore 1 zero_lt_one
  exact ⟨ε, η, hε, hη, hMatch⟩

end Schauder.Analyticity
