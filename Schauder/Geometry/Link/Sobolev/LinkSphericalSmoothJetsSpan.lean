import Schauder.Geometry.Link.Sobolev.LinkSphericalWeightedJetLinearity

namespace Schauder

open MeasureTheory
open scoped ContDiff ENNReal

/-- Taking the linear span does not enlarge the set of represented smooth jets. -/
theorem span_smoothLinkJets_eq {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (s : ℕ) :
    (↑(Submodule.span ℝ (smoothLinkJets A s)) : Set (LinkJetL2 A s)) =
      smoothLinkJets A s := by
  have hzero : (0 : LinkJetL2 A s) ∈ smoothLinkJets A s := by
    let u : SmoothNormalSection A := by
      refine ⟨fun _ => 0, ?_⟩
      intro i m
      change ContDiffOn ℝ m (fun _ : Vec l => (0 : Vec d)) (A.param i).source
      exact contDiffOn_const
    refine ⟨u, ?_⟩
    intro t
    rw [PiLp.zero_apply]
    filter_upwards [Lp.coeFn_zero (Vec d) (2 : ℝ≥0∞) (volume : Measure (Vec l))] with p hp
    have hval (θ : Γ) : u.val θ = (0 : ℝ) • u.val θ + (0 : ℝ) • u.val θ := by
      change (0 : sphericalNormalFiber Γ θ) = (0 : ℝ) • 0 + (0 : ℝ) • 0
      simp only [zero_smul, add_zero]
    have hw : weightedJetComponent A u t p = 0 := by
      simpa only [zero_smul, add_zero] using
        weightedJetComponent_linear_combination A hsphere u u u 0 0 hval t p
    exact hp.trans hw.symm
  have hlinear (x y : LinkJetL2 A s) (hx : x ∈ smoothLinkJets A s)
      (hy : y ∈ smoothLinkJets A s) (a b : ℝ) : a • x + b • y ∈ smoothLinkJets A s := by
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    let w : SmoothNormalSection A := by
      refine ⟨fun θ => a • u.val θ + b • v.val θ, ?_⟩
      intro i m
      exact ((u.property i m).const_smul a).add ((v.property i m).const_smul b)
    refine ⟨w, ?_⟩
    intro t
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
    filter_upwards [Lp.coeFn_add (a • x t) (b • y t), Lp.coeFn_smul a (x t),
      Lp.coeFn_smul b (y t), hu t, hv t] with p hadd ha hb hpu hpv
    simp only [Pi.add_apply] at hadd
    simp only [Pi.smul_apply] at ha hb
    rw [hadd, ha, hb, hpu, hpv]
    exact (weightedJetComponent_linear_combination A hsphere u v w a b (fun _ => rfl) t p).symm
  apply Set.Subset.antisymm
  · intro x hx
    refine Submodule.span_induction (p := fun x _ => x ∈ smoothLinkJets A s)
      (fun _ h => h) hzero ?_ ?_ hx
    · intro x y _ _ hx hy
      simpa only [one_smul] using hlinear x y hx hy 1 1
    · intro a x _ hx
      simpa only [zero_smul, add_zero] using hlinear x 0 hx hzero a 0
  · exact Submodule.subset_span

end Schauder
