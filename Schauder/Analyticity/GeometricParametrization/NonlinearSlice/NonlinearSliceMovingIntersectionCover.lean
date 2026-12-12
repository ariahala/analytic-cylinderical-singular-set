import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceIntersectionOverlap
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonHorizontalHolderJets

/-! # Finite comparison charts for physical intersections on a compact annulus -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The prescribed physical base point represented by a set of chart parameters. -/
def unitAnnulusTrialBase (A : LinkAtlas l Γ) (i : Fin A.count)
    (e : UnitAnnulusSliceParameters B l d n) : UnitAnnulusPhysicalBase Γ n :=
  (e.2.2.1, A.param i e.2.1.2, e.2.2.2)

/-- The physical normal displacement represented by a chart root. -/
noncomputable def unitAnnulusTrialDisplacement (A : LinkAtlas l Γ) (i : Fin A.count) (p₀ : Vec l)
    (e : UnitAnnulusSliceParameters B l d n) (z : UnitAnnulusSliceUnknowns A i p₀) : Vec d :=
  (unitAnnulusDecodeIntersectionRoot A i p₀ e.2.1.2 z).2.2

omit [NormedSpace ℝ B] in
/-- Small parameter and unknown balls decode into the prescribed moving physical
ball, and the decoded vector belongs to its reference normal fiber. -/
theorem exists_unitAnnulusTrialDecodeRadius
    (A : LinkAtlas l Γ) (i : Fin A.count) (x : ℝ × Vec l × Vec n)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hp : x.2.1 ∈ (A.param i).source)
    {η : ℝ} (hη : 0 < η) :
    let E := UnitAnnulusSliceParameters B l d n
    let X := UnitAnnulusSliceUnknowns A i x.2.1
    let e₀ := unitAnnulusSliceModelParameters B (d := d) x
    let z₀ : X := (x.1, x.2.1, 0)
    ∃ ρ > 0, ∀ e : E, e ∈ ball e₀ ρ → ∀ z ∈ ball z₀ ρ,
      let v := unitAnnulusDecodeIntersectionRoot A i x.2.1 e.2.1.2 z
      v ∈ ball (unitAnnulusPhysicalModel (unitAnnulusTrialBase A i e)) η ∧
        v.2.2 ∈ sphericalNormalFiber Γ (A.param i e.2.1.2) := by
  let E := UnitAnnulusSliceParameters B l d n
  let X := UnitAnnulusSliceUnknowns A i x.2.1
  let e₀ := unitAnnulusSliceModelParameters B (d := d) x
  let z₀ : X := (x.1, x.2.1, 0)
  let o := (e₀, z₀)
  obtain ⟨V, hV, hpV, _, hQ, hiso⟩ := exists_unitAnnulusBaseNormalCoordinates A i x.2.1 hsphere hp
  have hE : ContinuousAt (Prod.fst : E × X → E) o := continuousAt_fst
  have hX : ContinuousAt (Prod.snd : E × X → X) o := continuousAt_snd
  have hAngle := (A.param i).continuousAt hp
  have hBase : ContinuousAt (fun w : E × X => unitAnnulusPhysicalModel (unitAnnulusTrialBase A i w.1)) o :=
    hE.snd.snd.fst.prodMk ((hAngle.comp_of_eq hE.snd.fst.snd rfl).prodMk continuousAt_const)
  have hNormal : ContinuousAt (fun w : E × X => w.2.2.2.val) o :=
    continuous_subtype_val.continuousAt.comp hX.snd.snd
  have hT := ((hQ _ hpV).contDiffAt (hV.mem_nhds hpV)).continuousAt.comp_of_eq hE.snd.fst.snd rfl
  have hDec : ContinuousAt (fun w : E × X => unitAnnulusDecodeIntersectionRoot A i x.2.1 w.1.2.1.2 w.2) o :=
    hX.fst.prodMk ((hAngle.comp_of_eq hX.snd.fst rfl).prodMk (hT.clm_apply hNormal))
  have hDist := (hDec.dist hBase).eventually_lt_const
    (show dist (unitAnnulusDecodeIntersectionRoot A i x.2.1 e₀.2.1.2 z₀)
      (unitAnnulusPhysicalModel (unitAnnulusTrialBase A i e₀)) < η by
      simpa [z₀, e₀, unitAnnulusSliceModelParameters, unitAnnulusPhysicalModel,
        unitAnnulusTrialBase, unitAnnulusDecodeIntersectionRoot] using hη)
  have hIn : ∀ᶠ w : E × X in 𝓝 o, w.1.2.1.2 ∈ V :=
    hE.snd.fst.snd.eventually_mem (hV.mem_nhds hpV)
  obtain ⟨ρ, hρ, hBox⟩ := Metric.eventually_nhds_iff_ball.mp (hDist.and hIn)
  refine ⟨ρ, hρ, fun e he z hz => ?_⟩
  obtain ⟨hNear, heV⟩ := hBox (e,z) (max_lt (mem_ball.mp he) (mem_ball.mp hz))
  obtain ⟨Q, hQp⟩ := hiso _ heV
  refine ⟨hNear, ?_⟩
  change unitAnnulusBaseNormalCoordinates A i x.2.1 e.2.1.2 z.2.2.val ∈ _
  rw [← hQp z.2.2]
  exact (Q z.2.2).property

/-- Radii and estimates of a single fixed-trial comparison chart, valid for every
pair of horizontal heights obeying its prescribed input bounds. -/
structure UnitAnnulusPhysicalComparisonChart
    (A : LinkAtlas l Γ) (i : Fin A.count) (x₀ : ℝ × Vec l × Vec n)
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    (G : Set (ℝ × Vec l × Vec n)) (η : ℝ) (H : ℕ → ℝ) where
  radius : ℝ
  threshold : ℝ
  bound : ℕ → ℝ
  radius_pos : 0 < radius
  threshold_pos : 0 < threshold
  bound_nonneg : ∀ m, 0 ≤ bound m
  normalSmooth : ContDiffOn ℝ ∞
    (fun e : UnitAnnulusSliceParameters B l d n => unitAnnulusBaseNormalCoordinates A i x₀.2.1 e.2.1.2)
    (ball (unitAnnulusSliceModelParameters B x₀) radius)
  solve : ∀ h₀ h₁ : UnitAnnulusPhysicalBase Γ n → Vec d,
    UnitAnnulusHorizontalChartSmall A i G h₀ threshold →
    UnitAnnulusHorizontalChartSmall A i G h₁ threshold →
    ∀ a ∈ Icc (0 : ℝ) 1,
    (∀ k w, w ∈ G →
      ‖iteratedFDeriv ℝ k (unitAnnulusHorizontalChartField A i h₀) w‖ ≤ H k ∧
      ‖iteratedFDeriv ℝ k (unitAnnulusHorizontalChartField A i h₁ -
        unitAnnulusHorizontalChartField A i h₀) w‖ ≤ H k * a) →
    let E := UnitAnnulusSliceParameters B l d n
    let X := UnitAnnulusSliceUnknowns A i x₀.2.1
    let V := ball (unitAnnulusSliceModelParameters B (d := d) x₀) radius
    ∃ g : ℝ × E → X, ContDiffOn ℝ ∞ g (Ioo (-1 : ℝ) 2 ×ˢ V) ∧
      (∀ t ∈ Ioo (-1 : ℝ) 2, ∀ e ∈ V,
        let z := unitAnnulusDecodeIntersectionRoot A i x₀.2.1 e.2.1.2 (g (t,e))
        z ∈ ball (unitAnnulusPhysicalModel (unitAnnulusTrialBase A i e)) η ∧
        UnitAnnulusPhysicalIsRoot Θ T (fun w => (1-t) • h₀ w + t • h₁ w)
          e.1 e.2.1.1 (unitAnnulusTrialBase A i e) z) ∧
      ∀ m γ, 0 ≤ γ → γ ≤ 1 → HorizontalHolderBound V
        (fun e => unitAnnulusTrialDisplacement A i x₀.2.1 e (g (1,e)) -
          unitAnnulusTrialDisplacement A i x₀.2.1 e (g (0,e))) m γ (bound m * a)

/-- A finite set of comparison charts covers the compact annular cores, with one
lower threshold for the horizontal perturbations and trial parameters and one
upper bound at each derivative order. -/
theorem exists_finite_unitAnnulusPhysicalComparisonCharts
    (C : AnnularChartCover A) (rMin rMax baseRadius : ℝ)
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    (G : Fin C.count → Set (ℝ × Vec l × Vec n)) (η : ℝ) (H : ℕ → ℝ)
    (localChart : ∀ j (c : unitAnnulusClosedChartCore C j rMin rMax baseRadius),
      Nonempty (UnitAnnulusPhysicalComparisonChart A (C.index j) c.val Θ T (G j) η H)) :
    let K := fun j => unitAnnulusClosedChartCore (n := n) C j rMin rMax baseRadius
    ∃ (P : ∀ j, Finset (K j))
      (chart : ∀ j (c : K j), c ∈ P j →
        UnitAnnulusPhysicalComparisonChart A (C.index j) c.val Θ T (G j) η H)
      (δ : ℝ) (D : ℕ → ℝ), 0 < δ ∧ (∀ m, 0 ≤ D m) ∧
      (∀ j c (hc : c ∈ P j), δ ≤ (chart j c hc).threshold ∧ ∀ m, (chart j c hc).bound m ≤ D m) ∧
      ∀ j x, x ∈ K j → ∃ (c : K j) (hc : c ∈ P j),
        ∀ (a : Vec d) (b : B), ‖a‖ < δ → ‖b‖ < δ →
          (a, (b, x.2.1), x.1, x.2.2) ∈
            ball (unitAnnulusSliceModelParameters B (d := d) c.val) (chart j c hc).radius := by
  classical
  let K := fun j => unitAnnulusClosedChartCore (n := n) C j rMin rMax baseRadius
  let patch (j : Fin C.count) (c : K j) := (localChart j c).some
  let model : (ℝ × Vec l × Vec n) → UnitAnnulusSliceParameters B l d n := unitAnnulusSliceModelParameters B
  have hmodel : Continuous model := by
    change Continuous (fun x : ℝ × Vec l × Vec n => ((0 : Vec d), ((0 : B), x.2.1), x.1, x.2.2))
    fun_prop
  let O (j : Fin C.count) (c : K j) := model ⁻¹' ball (model c.val) ((patch j c).radius / 2)
  let L (j : Fin C.count) (c : K j) := min ((patch j c).radius / 2) (patch j c).threshold
  obtain ⟨δ, hδ, P, hCover, hL⟩ := exists_indexed_finset_subcover_with_le K
    (fun j => isCompact_unitAnnulusClosedChartCore C j rMin rMax baseRadius)
    O (fun _ _ => isOpen_ball.preimage hmodel)
    (fun j c => show model c.val ∈ ball (model c.val) ((patch j c).radius / 2) from
      mem_ball_self (half_pos (patch j c).radius_pos))
    L (fun j c => lt_min (half_pos (patch j c).radius_pos) (patch j c).threshold_pos)
  let D (m : ℕ) := ∑ j, ∑ c ∈ P j, (patch j c).bound m
  have hsum (j : Fin C.count) (m : ℕ) : 0 ≤ ∑ c ∈ P j, (patch j c).bound m :=
    Finset.sum_nonneg (fun c _ => (patch j c).bound_nonneg m)
  refine ⟨P, fun j c _ => patch j c, δ, D, hδ, fun m => Finset.sum_nonneg (fun j _ => hsum j m), ?_, ?_⟩
  · intro j c hc
    refine ⟨(hL j c hc).trans (min_le_right _ _), fun m => ?_⟩
    exact (Finset.single_le_sum (fun c _ => (patch j c).bound_nonneg m) hc).trans
      (Finset.single_le_sum (fun j _ => hsum j m) (Finset.mem_univ j))
  · intro j x hx
    obtain ⟨c, hc, hNear⟩ := mem_iUnion₂.mp (hCover j hx)
    refine ⟨c, hc, ?_⟩
    intro a b ha hb
    apply unitAnnulusSliceParameters_mem_ball_of_model_mem_half
      (unitAnnulusSliceModelParameters B c.val) x.2.1 x.1 x.2.2 a b
      ((hL j c hc).trans (min_le_left _ _)) ha hb hNear

/-- A finite set of physical comparison charts together with a common uniqueness
neighborhood and thresholds fixed before the horizontal heights are chosen. -/
structure UnitAnnulusPhysicalComparisonAtlas
    (C : AnnularChartCover A) (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    (G : Fin C.count → Set (ℝ × Vec l × Vec n)) (H : ℕ → ℝ) where
  tolerance : ℝ
  threshold : ℝ
  bound : ℕ → ℝ
  tolerance_pos : 0 < tolerance
  threshold_pos : 0 < threshold
  bound_nonneg : ∀ m, 0 ≤ bound m
  centers : ∀ j, Finset (unitAnnulusClosedChartCore (n := n) C j (1/2) 2 1)
  chart : ∀ j c, c ∈ centers j →
    UnitAnnulusPhysicalComparisonChart A (C.index j) c.val Θ T (G j) tolerance H
  bounds : ∀ j c (hc : c ∈ centers j), threshold ≤ (chart j c hc).threshold ∧
    ∀ m, (chart j c hc).bound m ≤ bound m
  covers : ∀ j x, x ∈ unitAnnulusClosedChartCore C j (1/2) 2 1 →
    ∃ c, ∃ hc : c ∈ centers j, ∀ (a : Vec d) (b : B), ‖a‖ < threshold → ‖b‖ < threshold →
      (a, (b, x.2.1), x.1, x.2.2) ∈
        ball (unitAnnulusSliceModelParameters B (d := d) c.val) (chart j c hc).radius
  root : ∀ h₀ h₁ : UnitAnnulusPhysicalBase Γ n → Vec d,
    (∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) h₀ threshold ∧
      UnitAnnulusHorizontalChartSmall A (C.index j) (G j) h₁ threshold) →
    ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ x ∈ unitAnnulusClosedPhysicalCore Γ n (1/2) 2 1,
    ∀ (a : Vec d) (b : B), ‖a‖ < threshold → ‖b‖ < threshold →
      ∃! z : UnitAnnulusPhysicalRoot Γ, z ∈ ball (unitAnnulusPhysicalModel x) tolerance ∧
        UnitAnnulusPhysicalIsRoot Θ T (fun w => (1-t) • h₀ w + t • h₁ w) a b x z

/-- One physical root of the interpolated equation, represented on each selected
chart by a smooth family whose endpoint normal displacements obey the atlas bounds. -/
def UnitAnnulusPhysicalComparisonAtlas.Realizes
    {C : AnnularChartCover A} {Θ : B × Γ → Vec d} {T : B × Γ → Vec d →L[ℝ] Vec d}
    {G : Fin C.count → Set (ℝ × Vec l × Vec n)} {H : ℕ → ℝ}
    (D : UnitAnnulusPhysicalComparisonAtlas C Θ T G H)
    (h₀ h₁ : UnitAnnulusPhysicalBase Γ n → Vec d)
    (a : ℝ) : Prop :=
    ∃ z : ℝ → Vec d → B → UnitAnnulusPhysicalBase Γ n → UnitAnnulusPhysicalRoot Γ,
      (∀ t ∈ Ioo (-1 : ℝ) 2, ∀ x ∈ unitAnnulusClosedPhysicalCore Γ n (1/2) 2 1,
        ∀ (v : Vec d) (b : B), ‖v‖ < D.threshold → ‖b‖ < D.threshold →
        z t v b x ∈ ball (unitAnnulusPhysicalModel x) D.tolerance ∧
          UnitAnnulusPhysicalIsRoot Θ T (fun w => (1-t) • h₀ w + t • h₁ w) v b x (z t v b x)) ∧
      ∀ j c (hc : c ∈ D.centers j),
        let i := C.index j
        let E := UnitAnnulusSliceParameters B l d n
        let X := UnitAnnulusSliceUnknowns A i c.val.2.1
        let V := ball (unitAnnulusSliceModelParameters B (d := d) c.val) (D.chart j c hc).radius
        ∃ g : ℝ × E → X, ContDiffOn ℝ ∞ g (Ioo (-1 : ℝ) 2 ×ˢ V) ∧
          (∀ t ∈ Ioo (-1 : ℝ) 2, ∀ e ∈ V, unitAnnulusTrialBase A i e ∈ unitAnnulusClosedPhysicalCore Γ n (1/2) 2 1 →
            ‖e.1‖ < D.threshold → ‖e.2.1.1‖ < D.threshold →
            unitAnnulusDecodeIntersectionRoot A i c.val.2.1 e.2.1.2 (g (t,e)) =
              z t e.1 e.2.1.1 (unitAnnulusTrialBase A i e)) ∧
          ∀ m γ, 0 ≤ γ → γ ≤ 1 → HorizontalHolderBound V
            (fun e => unitAnnulusTrialDisplacement A i c.val.2.1 e (g (1,e)) -
              unitAnnulusTrialDisplacement A i c.val.2.1 e (g (0,e))) m γ (D.bound m*a)

/-- The chart estimates refer to a single physical root on the compact annulus.
Every chart representative agrees with that root wherever its trial parameters
and physical base point lie in the covered region. -/
theorem UnitAnnulusPhysicalComparisonAtlas.compare
    {C : AnnularChartCover A} {Θ : B × Γ → Vec d} {T : B × Γ → Vec d →L[ℝ] Vec d}
    {G : Fin C.count → Set (ℝ × Vec l × Vec n)} {H : ℕ → ℝ}
    (D : UnitAnnulusPhysicalComparisonAtlas C Θ T G H)
    (h₀ h₁ : UnitAnnulusPhysicalBase Γ n → Vec d)
    (hsmall : ∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) h₀ D.threshold ∧
      UnitAnnulusHorizontalChartSmall A (C.index j) (G j) h₁ D.threshold)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hjets : ∀ j k w, w ∈ G j →
      ‖iteratedFDeriv ℝ k (unitAnnulusHorizontalChartField A (C.index j) h₀) w‖ ≤ H k ∧
      ‖iteratedFDeriv ℝ k (unitAnnulusHorizontalChartField A (C.index j) h₁ -
        unitAnnulusHorizontalChartField A (C.index j) h₀) w‖ ≤ H k * a) :
    D.Realizes h₀ h₁ a := by
  classical
  let Valid (t : ℝ) (v : Vec d) (b : B) (x : UnitAnnulusPhysicalBase Γ n) :=
    t ∈ Ioo (-1 : ℝ) 2 ∧ x ∈ unitAnnulusClosedPhysicalCore Γ n (1/2) 2 1 ∧
      ‖v‖ < D.threshold ∧ ‖b‖ < D.threshold
  have hRoot (t : ℝ) (v : Vec d) (b : B) (x : UnitAnnulusPhysicalBase Γ n) (h : Valid t v b x) :=
    D.root h₀ h₁ hsmall t h.1 x h.2.1 v b h.2.2.1 h.2.2.2
  let z (t : ℝ) (v : Vec d) (b : B) (x : UnitAnnulusPhysicalBase Γ n) :=
    if h : Valid t v b x then (hRoot t v b x h).exists.choose else unitAnnulusPhysicalModel x
  have hz (t : ℝ) (v : Vec d) (b : B) (x : UnitAnnulusPhysicalBase Γ n) (h : Valid t v b x) :
      z t v b x ∈ ball (unitAnnulusPhysicalModel x) D.tolerance ∧
        UnitAnnulusPhysicalIsRoot Θ T (fun w => (1-t) • h₀ w + t • h₁ w) v b x (z t v b x) := by
    simpa only [z, dite_eq_left h] using (hRoot t v b x h).exists.choose_spec
  refine ⟨z, fun t ht x hx v b hv hb => hz t v b x ⟨ht,hx,hv,hb⟩, ?_⟩
  intro j c hc
  obtain ⟨hle,hD⟩ := D.bounds j c hc
  obtain ⟨g,hg,hnear,hgBound⟩ := (D.chart j c hc).solve h₀ h₁
    ((hsmall j).1.mono hle) ((hsmall j).2.mono hle) a ha (hjets j)
  refine ⟨g,hg,?_,?_⟩
  · intro t ht e he hx hv hb
    exact (hRoot t e.1 e.2.1.1 _ ⟨ht,hx,hv,hb⟩).unique
      (hnear t ht e he) (hz t e.1 e.2.1.1 _ ⟨ht,hx,hv,hb⟩)
  · intro m γ hγ hγ'
    have h := hgBound m γ hγ hγ'
    have hB := mul_le_mul_of_nonneg_right (hD m) ha.1
    exact ⟨fun k hk e he => (h.1 k hk e he).trans hB,
      fun e he f hf => (h.2 e he f hf).trans (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg dist_nonneg _))⟩

end Schauder.Analyticity
