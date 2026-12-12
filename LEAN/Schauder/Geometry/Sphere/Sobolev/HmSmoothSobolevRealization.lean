import Schauder.Geometry.Sphere.Sobolev.HmAllOrderTangentFrameJets
import Schauder.Geometry.Sphere.Sobolev.HmContinuousValueJetMemLp
import Schauder.Geometry.Sphere.Sobolev.HmSobolevRestriction

/-! Every smooth tangent field supplies coherent jets in the completed
sphere Sobolev spaces. -/

namespace Schauder

open MeasureTheory
open scoped InnerProductSpace

theorem LinkAtlas.memLp_hmWeightedJet_all_orders (P : LinkAtlas 2 hmSphere)
    (u : hmSphere → Vec 3) (htan : ∀ θ, ⟪u θ, θ.val⟫_ℝ = 0)
    (hsmooth : ∀ (i : Fin P.count) (m : ℕ),
      ContDiffOn ℝ m (fun p => u ((P.param i) p)) (P.param i).source)
    {s : ℕ} (t : LinkJetIndex P s) :
    MemLp (hmWeightedJet P u t) 2 (volume : Measure (Vec 2)) := by
  obtain ⟨F, hF, hchart⟩ := P.exists_continuous_hmTangentFrameJet u htan hsmooth t.1.val t.2.2
  let i := t.2.1
  have he : hmWeightedJet P u t =
      hmWeightedJet P (s := 0) F ⟨0, (i, Fin.elim0)⟩ := by
    funext p
    unfold hmWeightedJet
    by_cases hp : p ∈ P.integrationCell i
    · simp only [show t.2.1 = i from rfl, Set.indicator_of_mem hp]
      change Real.sqrt (Real.sqrt (linkChartMetric (P.param i) p).det) •
        hmTangentFrameJet (P.param i) u t.1.val t.2.2 p = _
      rw [← hchart i p hp.1]
      simp only [hmChartJet, Fin.val_zero, Fin.prod_univ_zero, one_smul,
        Fintype.sum_unique]
    · simp only [show t.2.1 = i from rfl, Set.indicator_of_notMem hp]
  rw [he]
  exact P.memLp_hmWeightedJet_zero_of_continuous F hF ⟨0, (i, Fin.elim0)⟩

noncomputable section

variable (P : LinkAtlas 2 hmSphere) (u : hmSphere → Vec 3)
  (htan : ∀ θ, ⟪u θ, θ.val⟫_ℝ = 0)
  (hsmooth : ∀ (i : Fin P.count) (m : ℕ),
    ContDiffOn ℝ m (fun p => u ((P.param i) p)) (P.param i).source)

/-- The square-integrable weighted jet of a smooth tangent field. -/
def smoothHmTangentSobolev (s : ℕ) : ↥(hmTangentSobolevSubspace P s) := by
  let hLp (t : LinkJetIndex P s) := P.memLp_hmWeightedJet_all_orders u htan hsmooth t
  let v : LinkJetL2 P s := WithLp.toLp 2 (fun t => (hLp t).toLp (hmWeightedJet P u t))
  refine ⟨v, ?_⟩
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  exact ⟨u, htan, hsmooth, fun t => (hLp t).coeFn_toLp⟩

theorem ae_smoothHmTangentSobolev {s : ℕ} (t : LinkJetIndex P s) :
    ∀ᵐ p ∂(volume : Measure (Vec 2)), ((smoothHmTangentSobolev P u htan hsmooth s).val t) p =
      hmWeightedJet P u t p :=
  (P.memLp_hmWeightedJet_all_orders u htan hsmooth t).coeFn_toLp

theorem lowerHmTangentSobolevCLM_smoothHmTangentSobolev {r s : ℕ} (h : r ≤ s) :
    lowerHmTangentSobolevCLM P h (smoothHmTangentSobolev P u htan hsmooth s) =
      smoothHmTangentSobolev P u htan hsmooth r := by
  apply Subtype.ext
  change restrictLinkJetCLM P h (smoothHmTangentSobolev P u htan hsmooth s).val =
    (smoothHmTangentSobolev P u htan hsmooth r).val
  ext t
  let t' : LinkJetIndex P s :=
    ⟨⟨t.1.val, Nat.lt_succ_of_le ((Nat.le_of_lt_succ t.1.isLt).trans h)⟩, t.2⟩
  rw [restrictLinkJetCLM_apply]
  filter_upwards [ae_smoothHmTangentSobolev P u htan hsmooth t',
    ae_smoothHmTangentSobolev P u htan hsmooth t] with p hs hr
  exact hs.trans hr.symm

include htan hsmooth in
theorem exists_coherent_smoothHmTangentSobolev :
    ∃ J : (s : ℕ) → ↥(hmTangentSobolevSubspace P s),
      (∀ (s : ℕ) (t : LinkJetIndex P s), ∀ᵐ p ∂(volume : Measure (Vec 2)),
        ((J s).val t) p = hmWeightedJet P u t p) ∧
      (∀ (r s : ℕ) (h : r ≤ s), lowerHmTangentSobolevCLM P h (J s) = J r) :=
  ⟨smoothHmTangentSobolev P u htan hsmooth, fun _ t => ae_smoothHmTangentSobolev P u htan hsmooth t,
    fun _ _ h => lowerHmTangentSobolevCLM_smoothHmTangentSobolev P u htan hsmooth h⟩

end

end Schauder
