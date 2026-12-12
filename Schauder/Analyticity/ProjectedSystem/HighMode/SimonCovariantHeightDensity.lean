import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHeightPureJetSlots

/-! # The angular source in divided-height and normal connection jets -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

/-- Chart density evaluated on the normal connection derivative. The
discarded tangential derivative is recovered from the moving normal projection
and the value of the divided height. -/
noncomputable def simonCovariantHeightJetDensity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : LinkAtlas l Γ) (v : E → NormalSection Γ) (hk : k = l+1) (i : Fin A.count)
    (x : Vec l) (β : E) (a : Point n →L[ℝ] Vec d) (t : Point n →L[ℝ] E)
    (q : Vec d) (h : Point n →L[ℝ] Vec d) (ς : Vec l →L[ℝ] Vec d) : ℝ :=
  let N := fun y => (sphericalNormalFiber Γ (A.param i y)).starProjection
  simonSliceEuclideanJetDensity A v hk i x β a t q h ((fderiv ℝ N x).flip q + ς)

namespace SimonPhysicalSlice
variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

/-- On any smooth angular normal test, the source path varies exactly the
independent divided height and its covariant derivative in the directions
of the normal section and its covariant derivative, respectively. -/
theorem normalHeightJetDensityPath_zero_eq_covariant (hk : k = l+1) (i : Fin A.count)
    (u : SmoothNormalSection A) (p : SimonAnnularCenter n τ) (x : Vec l) (hx : x ∈ (A.param i).source) (t : ℝ) :
    let η := fun y => (u.val (A.param i y)).val
    let Q := fun y => P.dividedHeight p.val (A.param i y)
    let N := (sphericalNormalFiber Γ (A.param i x)).starProjection
    P.normalHeightJetDensityPath hk i u 0 p.val x t =
      simonCovariantHeightJetDensity A v hk i x (P.gauge p.val).2
        (fderiv ℝ (fun y => (P.gauge y).1) p.val) (p.val.1 • fderiv ℝ (fun y => (P.gauge y).2) p.val)
        (Q x + t • η x) (fderiv ℝ (fun y => P.height y (A.param i x)) p.val)
        (N.comp (fderiv ℝ Q x) + t • N.comp (fderiv ℝ η x)) /
        Real.sqrt (linkChartMetric (A.param i) x).det := by
  intro η Q N
  let pr := fun y => (sphericalNormalFiber Γ (A.param i y)).starProjection
  have hpr : DifferentiableAt ℝ pr x :=
    (A.contDiffAt_sphericalNormalProjection hsphere hx 1).differentiableAt (by decide)
  have hη : DifferentiableAt ℝ η x := ((u.property i 1).contDiffAt
    ((A.param i).open_source.mem_nhds hx)).differentiableAt (by decide)
  have hO := isOpen_iUnion_physicalAnnularBaseBall (fun c : SimonAnnularCenter n τ => c.val)
  have hz : (p.val,x) ∈ (⋃ c : SimonAnnularCenter n τ, physicalAnnularBaseBall c.val) ×ˢ (A.param i).source :=
    ⟨simonBase_subset_iUnion_physicalAnnularBaseBall τ p.property,hx⟩
  have hQ : DifferentiableAt ℝ Q x :=
    ((P.dividedHeight_chart_smooth i).contDiffAt ((hO.prod (A.param i).open_source).mem_nhds hz)).differentiableAt
      (by simp) |>.comp x (f := fun y => (p.val,y)) ((differentiableAt_const p.val).prodMk differentiableAt_id)
  let H := fun y => Q y + t • η y
  have hH := hQ.hasFDerivAt.add (hη.hasFDerivAt.const_smul t)
  have hH' : fderiv ℝ H x = fderiv ℝ Q x + t • fderiv ℝ η x := hH.fderiv
  have hfix (y) : pr y (H y) = H y :=
    Submodule.starProjection_eq_self_iff.mpr ((sphericalNormalFiber Γ (A.param i y)).add_mem
      ((P.dividedHeight_normalized p).1 _) ((sphericalNormalFiber Γ (A.param i y)).smul_mem t (u.val (A.param i y)).property))
  have he : (fderiv ℝ pr x).flip (Q x + t • η x) + (N.comp (fderiv ℝ Q x) + t • N.comp (fderiv ℝ η x)) =
      fderiv ℝ Q x + t • fderiv ℝ η x := by
    ext ξ : 1
    have hh := fderiv_fixed_projection hpr hH.differentiableAt hfix ξ
    change (fderiv ℝ H x) ξ = (fderiv ℝ pr x ξ) (H x) + pr x (fderiv ℝ H x ξ) at hh
    rw [hH'] at hh
    simpa only [H,N,pr,add_apply,smul_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply,map_add,map_smul] using hh.symm
  rw [P.normalHeightJetDensityPath_zero_eq hk i u p.val x p.property.1.1.ne' hx t]
  let e := simonSliceEuclideanJetDensity A v hk i x (P.gauge p.val).2
    (fderiv ℝ (fun y => (P.gauge y).1) p.val) (p.val.1 • fderiv ℝ (fun y => (P.gauge y).2) p.val)
    (Q x + t • η x) (fderiv ℝ (fun y => P.height y (A.param i x)) p.val)
  exact congrArg (fun G => e G / Real.sqrt (linkChartMetric (A.param i) x).det) he.symm

end SimonPhysicalSlice
end Schauder.Analyticity
