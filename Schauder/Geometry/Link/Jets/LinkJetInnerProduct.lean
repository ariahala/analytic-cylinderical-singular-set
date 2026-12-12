import Schauder.Geometry.Link.Charts.LinkTangentFiber

/-! The geometric angular pairing of represented smooth order-zero jets. -/

namespace Schauder

open MeasureTheory Bundle
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The order-zero jet pairing agrees with the integral of the ambient inner
product of the represented normal sections against the induced link volume. -/
theorem inner_smoothLinkJet_zero (A : LinkAtlas l Γ)
    (u w : SmoothNormalSection A) (v z : LinkJetL2 A 0)
    (hv : ∀ t : LinkJetIndex A 0, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (v t) p = weightedJetComponent A u t p)
    (hz : ∀ t : LinkJetIndex A 0, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (z t) p = weightedJetComponent A w t p) :
    ⟪v, z⟫_ℝ = ∫ θ, ⟪(u.val θ).val, (w.val θ).val⟫_ℝ ∂A.riemannianVolume := by
  let uAdd : SmoothNormalSection A := by
    refine ⟨fun θ => u.val θ + w.val θ, ?_⟩
    intro i m
    exact (u.property i m).add (w.property i m)
  have hframe (x : Vec l → Γ) (b : NormalSection Γ)
      (a : Fin 0 → Fin d) (p : Vec l) :
      linkFrameJet x b 0 a p = (b (x p)).val := by
    simp [linkFrameJet, linkChartJet]
  have hweighted (t : LinkJetIndex A 0) (p : Vec l) :
      weightedJetComponent A uAdd t p =
        weightedJetComponent A u t p + weightedJetComponent A w t p := by
    rcases t with ⟨j, i, a⟩
    have hj : j = 0 := Fin.eq_zero j
    subst j
    unfold weightedJetComponent
    by_cases hp : p ∈ A.integrationCell i
    · simp only [Set.indicator_of_mem hp]
      let weight : ℝ := Real.sqrt (Real.sqrt (linkChartMetric (A.param i) p).det)
      change weight • linkFrameJet (A.param i) uAdd.val 0 a p =
        weight • linkFrameJet (A.param i) u.val 0 a p +
          weight • linkFrameJet (A.param i) w.val 0 a p
      rw [hframe (A.param i) uAdd.val a p, hframe (A.param i) u.val a p,
        hframe (A.param i) w.val a p]
      exact smul_add weight (u.val ((A.param i) p)).val (w.val ((A.param i) p)).val
    · simp only [Set.indicator_of_notMem hp, add_zero]
  have hvz (t : LinkJetIndex A 0) :
      ∀ᵐ p ∂(volume : Measure (Vec l)),
        ((v + z) t) p = weightedJetComponent A uAdd t p := by
    rw [PiLp.add_apply]
    filter_upwards [MeasureTheory.Lp.coeFn_add (v t) (z t), hv t, hz t]
      with p hadd hpu hpw
    exact hadd.trans ((congrArg₂ (· + ·) hpu hpw).trans (hweighted t p).symm)

  letI := A.chartedSpace
  letI := A.isManifold
  letI : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  letI : IsFiniteMeasure A.riemannianVolume := by
    letI : RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ) :=
      ⟨A.inducedMetric.toRiemannianMetric⟩
    letI := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
    letI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, Vec l)) (n := ∞) (F := Vec l)
      (V := fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ)
    change IsFiniteMeasure (TauCeti.riemannianVolume (𝓘(ℝ, Vec l)) Γ)
    infer_instance

  let f (θ : Γ) : ℝ := ‖(u.val θ).val‖ ^ 2
  let g (θ : Γ) : ℝ := ‖(w.val θ).val‖ ^ 2
  let h (θ : Γ) : ℝ := ⟪(u.val θ).val, (w.val θ).val⟫_ℝ
  have hcu : Continuous (fun θ : Γ => (u.val θ).val) :=
    (SmoothNormalSection.contMDiff_ambient A u).continuous
  have hcw : Continuous (fun θ : Γ => (w.val θ).val) :=
    (SmoothNormalSection.contMDiff_ambient A w).continuous
  have hf : Integrable f A.riemannianVolume :=
    (hcu.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hg : Integrable g A.riemannianVolume :=
    (hcw.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hh : Integrable h A.riemannianVolume :=
    (hcu.inner hcw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace h)

  have hpoint : (fun θ : Γ => ‖(uAdd.val θ).val‖ ^ 2) =
      fun θ => (f θ + 2 * h θ) + g θ := by
    funext θ
    change ‖(u.val θ).val + (w.val θ).val‖ ^ 2 =
      (‖(u.val θ).val‖ ^ 2 + 2 * ⟪(u.val θ).val, (w.val θ).val⟫_ℝ) +
        ‖(w.val θ).val‖ ^ 2
    linarith only [norm_add_sq_real (u.val θ).val (w.val θ).val]
  have hsum : (∫ θ, ‖(uAdd.val θ).val‖ ^ 2 ∂A.riemannianVolume) =
      (∫ θ, f θ ∂A.riemannianVolume) + 2 * (∫ θ, h θ ∂A.riemannianVolume) +
        (∫ θ, g θ ∂A.riemannianVolume) := by
    rw [hpoint]
    have hfg : (∫ θ, f θ + 2 * h θ ∂A.riemannianVolume) =
        (∫ θ, f θ ∂A.riemannianVolume) + (∫ θ, 2 * h θ ∂A.riemannianVolume) :=
      integral_add hf (hh.const_mul 2)
    calc
      (∫ θ, (f θ + 2 * h θ) + g θ ∂A.riemannianVolume) =
          (∫ θ, f θ + 2 * h θ ∂A.riemannianVolume) +
            (∫ θ, g θ ∂A.riemannianVolume) :=
        integral_add (hf.add (hh.const_mul 2)) hg
      _ = _ := by rw [hfg, integral_const_mul]
  have hn_v : ‖v‖ ^ 2 = ∫ θ, f θ ∂A.riemannianVolume :=
    norm_sq_smoothLinkJet_zero A u v hv
  have hn_z : ‖z‖ ^ 2 = ∫ θ, g θ ∂A.riemannianVolume :=
    norm_sq_smoothLinkJet_zero A w z hz
  have hn_add := (norm_sq_smoothLinkJet_zero A uAdd (v + z) hvz).trans hsum
  change ⟪v, z⟫_ℝ = ∫ θ, h θ ∂A.riemannianVolume
  linarith only [norm_add_sq_real v z, hn_v, hn_z, hn_add]

end

end Schauder
