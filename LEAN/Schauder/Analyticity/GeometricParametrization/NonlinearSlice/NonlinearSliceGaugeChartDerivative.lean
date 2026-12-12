import Schauder.Geometry.Link.Charts.LinkIntrinsicAtlas

/-! The derivative in the trial parameters of a locally chart-smooth section. -/

namespace Schauder.Analyticity

open ContinuousLinearMap Filter
open scoped ContDiff Topology

variable {l d : ℕ} {Γ : Set (Vec d)}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint smoothness in the trial variables and one angular chart at the given point. -/
def UnitAnnulusChartSmoothAt (A : LinkAtlas l Γ) (F : E × Γ → Vec d) (x : E × Γ) : Prop :=
  ∃ (i : Fin A.count) (p : Vec l), p ∈ (A.param i).source ∧ A.param i p = x.2 ∧
    ContDiffAt ℝ ∞ (fun w : E × Vec l => F (w.1, A.param i w.2)) (x.1, p)

/-- A chart-smooth family is continuous and has a partial derivative in the
trial variables that is jointly continuous in the trial variables and angle. -/
theorem UnitAnnulusChartSmoothAt.continuousAt_and_trialDerivative
    {A : LinkAtlas l Γ} {F : E × Γ → Vec d} {x : E × Γ}
    (h : UnitAnnulusChartSmoothAt A F x) :
    ContinuousAt F x ∧
      HasFDerivAt (fun z : E => F (z, x.2)) (fderiv ℝ (fun z : E => F (z, x.2)) x.1) x.1 ∧
      ContinuousAt (fun w : E × Γ => fderiv ℝ (fun z : E => F (z, w.2)) w.1) x := by
  obtain ⟨i, p, hp, hθ, hsmooth⟩ := h
  let e := A.param i
  let g (w : E × Vec l) := F (w.1, e w.2)
  let coord (w : E × Γ) : E × Vec l := (w.1, e.symm w.2)
  have he : x.2 ∈ e.target := hθ ▸ e.map_source hp
  have heq : coord x = (x.1, p) := by
    change (x.1, e.symm x.2) = (x.1, p)
    rw [← hθ, e.left_inv hp]
  have hc : ContinuousAt coord x :=
    continuousAt_fst.prodMk ((e.continuousAt_symm he).comp continuousAt_snd)
  have htarget : ∀ᶠ w in 𝓝 x, w.2 ∈ e.target :=
    (continuousAt_snd : ContinuousAt (fun w : E × Γ => w.2) x).eventually_mem
      (e.open_target.mem_nhds he)
  have hg : ContDiffAt ℝ ∞ g (coord x) := heq.symm ▸ hsmooth
  have hvalue : ContinuousAt F x := by
    apply (hg.continuousAt.comp hc).congr
    filter_upwards [htarget] with w hw
    change F (w.1, e (e.symm w.2)) = F w
    rw [e.right_inv hw]
  let incl : E →L[ℝ] E × Vec l := inl ℝ E (Vec l)
  have hpartial (w : E × Γ) (hw : w.2 ∈ e.target)
      (hdiff : DifferentiableAt ℝ g (coord w)) :
      HasFDerivAt (fun z : E => F (z, w.2)) ((fderiv ℝ g (coord w)).comp incl) w.1 := by
    have hinput : HasFDerivAt (fun z : E => (z, e.symm w.2)) incl w.1 :=
      hasFDerivAt_prodMk_left w.1 (e.symm w.2)
    apply (hdiff.hasFDerivAt.comp w.1 hinput).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun z => by
      change F (z, w.2) = F (z, e (e.symm w.2))
      rw [e.right_inv hw]
  have hfirst : ContDiffAt ℝ 1 g (coord x) := hg.of_le (by simp)
  have hd := hpartial x he (hfirst.differentiableAt one_ne_zero)
  refine ⟨hvalue, hd.fderiv ▸ hd, ?_⟩
  have hderiv : ContinuousAt (fun w : E × Γ => (fderiv ℝ g (coord w)).comp incl) x :=
    ((hg.continuousAt_fderiv (by simp)).comp hc).clm_comp continuousAt_const
  have hnear : ∀ᶠ w in 𝓝 x, ContDiffAt ℝ 1 g (coord w) :=
    hc.eventually (hfirst.eventually (by simp))
  apply hderiv.congr
  filter_upwards [htarget, hnear] with w hw hgw
  exact (hpartial w hw (hgw.differentiableAt one_ne_zero)).fderiv.symm

end Schauder.Analyticity
