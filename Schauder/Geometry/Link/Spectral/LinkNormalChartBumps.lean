import Schauder.Geometry.Link.Spectral.LinkJacobiResolventChartTest
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Smooth normal sections localized to precompact link charts. -/

namespace Schauder

open Set Metric
open scoped ContDiff InnerProductSpace Topology

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- In positive codimension, every closed chart ball contained in the chart source
supports a smooth normal section that is nonzero at its center. -/
theorem LinkAtlas.exists_smoothNormalSection_chart_bump (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hd : l + 1 < d)
    (i : Fin A.count) {p : Vec l} {r : ℝ} (hr : 0 < r)
    (hsource : closedBall p r ⊆ (A.param i).source) :
    ∃ W : SmoothNormalSection A,
      (W.val (A.param i p)).val ≠ 0 ∧
      ∀ θ ∉ (A.param i) '' closedBall p r, (W.val θ).val = 0 := by
  have hp := hsource (mem_closedBall_self hr.le)
  let T := fderiv ℝ (fun z : ℝ × Vec l => z.1 • (A.param i z.2).val) (1, p)
  have hT : Function.Injective T := A.injective_fderiv_coneChart hsphere hp
  have hnormal : sphericalNormalFiber Γ (A.param i p) = T.toLinearMap.rangeᗮ :=
    A.sphericalNormalFiber_eq_orthogonal_coneChart hp
  have hdim := Submodule.finrank_add_finrank_orthogonal T.toLinearMap.range
  rw [← hnormal, LinearMap.finrank_range_of_inj (f := T.toLinearMap) hT] at hdim
  obtain ⟨w, hw, hwne⟩ :=
    (sphericalNormalFiber Γ (A.param i p)).ne_bot_iff.mp (by
      intro he
      rw [he, finrank_bot, Nat.add_zero] at hdim
      exact hd.ne (by simpa [Vec, Nat.add_comm] using hdim))
  let b : ContDiffBump p := ⟨r / 2, r, by positivity, by linarith⟩
  let φ : Vec l → Vec d := fun x => b x • w
  have hφ : ContDiff ℝ ∞ φ := b.contDiff.smul contDiff_const
  have hsupport : tsupport φ ⊆ closedBall p r := by
    rw [← show tsupport b = closedBall p r from b.tsupport_eq]
    exact tsupport_smul_subset_left (f := (b : Vec l → ℝ)) (g := fun _ => w)
  have hcompact : HasCompactSupport φ :=
    (isCompact_closedBall p r).of_isClosed_subset (isClosed_tsupport φ) hsupport
  obtain ⟨W, hW, hzero⟩ :=
    A.exists_smoothNormalSection_chart_test hsphere i φ hφ hcompact (hsupport.trans hsource)
  have hb : b p = 1 := b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
  have hφp : φ p = w := by simp [φ, hb]
  refine ⟨W, ?_, fun θ hθ => hzero θ (fun h => hθ (Set.image_mono hsupport h))⟩
  rw [hW p hp, hφp, (sphericalNormalFiber Γ (A.param i p)).starProjection_eq_self_iff.mpr hw]
  exact hwne

end Schauder
