import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyImplicitGraph
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyReducedObstruction

/-! # The normalized implicit graph in the original height space

The inclusion `I` and coordinate projection `π` give complementary coordinates
in the height space. The complementary curvature is `Q ∘ M`. The hypotheses on
its linearization concern only its action on the two summands at the origin. -/

namespace Schauder.Analyticity

open Filter
open scoped Topology

variable {E S T Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A normalized parametrization of the small solutions to the complementary equation. -/
structure IsNormalizedProjectedGraph (π : S →L[ℝ] E) (I : E →L[ℝ] S)
    (M : S → T) (Q : T →L[ℝ] Y) (V : E → S) : Prop where
  zero : V 0 = 0
  analyticAt : AnalyticAt ℝ V 0
  derivative : HasFDerivAt V I 0
  parameter : ∀ b, π (V b) = b
  projected : ∀ᶠ b in 𝓝 0, Q (M (V b)) = 0
  unique : ∀ᶠ s in 𝓝 0, Q (M s) = 0 ↔ s = V (π s)

/-- In each parameter direction there is a curve of zeros in the height space
whose projected velocity is the prescribed direction. -/
def HasNormalizedZeroCurves (π : S →L[ℝ] E) (M : S → T) : Prop :=
  ∀ v : E, ∃ w : ℝ → S, Tendsto w (𝓝 0) (𝓝 0) ∧ π (w 0) = 0 ∧
    HasDerivAt (fun t => π (w t)) v 0 ∧ ∀ᶠ t in 𝓝 0, M (w t) = 0

/-- Solve the complementary equation, then use integrating curves to obtain
the full equation on the same normalized graph after shrinking its germ. -/
theorem exists_normalizedProjectedGraph [CompleteSpace E] [CompleteSpace S] [CompleteSpace Y]
    (π : S →L[ℝ] E) (I : E →L[ℝ] S) (hπ : ∀ b, π (I b) = b)
    (M : S → T) (Q : T →L[ℝ] Y) (L : π.ker ≃L[ℝ] Y)
    (hM : AnalyticAt ℝ M 0) (hM₀ : M 0 = 0)
    (hker : ∀ b, Q (fderiv ℝ M 0 (I b)) = 0)
    (hcomp : ∀ x : π.ker, Q (fderiv ℝ M 0 x.val) = L x) :
    ∃ V : E → S, IsNormalizedProjectedGraph π I M Q V ∧
      (HasNormalizedZeroCurves π M →
        (∀ᶠ b in 𝓝 0, M (V b) = 0) ∧
        ∀ᶠ s in 𝓝 0, M s = 0 ↔ s = V (π s)) := by
  have : CompleteSpace π.ker := π.isClosed_ker.completeSpace_coe
  let R₀ := ContinuousLinearMap.id ℝ S - I.comp π
  let R := R₀.codRestrict π.ker (fun s => by change π (s - I (π s)) = 0; rw [map_sub, hπ, sub_self])
  let J : E × π.ker →L[ℝ] S :=
    I.comp (ContinuousLinearMap.fst ℝ E π.ker) +
      π.ker.subtypeL.comp (ContinuousLinearMap.snd ℝ E π.ker)
  have hJ (p : E × π.ker) : J p = I p.1 + p.2.val := rfl
  have hR (s : S) : (R s).val = s - I (π s) := rfl
  have hJR (s : S) : J (π s, R s) = s := by rw [hJ, hR]; abel
  let B : E × π.ker → T := fun p => M (J p)
  have hB : AnalyticAt ℝ B 0 := (show AnalyticAt ℝ M (J 0) by simpa using hM).comp (J.analyticAt 0)
  have hB₀ : B 0 = 0 := by simp [B, hM₀]
  have hF : AnalyticAt ℝ (fun p => Q (B p)) 0 := (Q.analyticAt _).comp hB
  have hDF := Q.hasFDerivAt.comp (0 : E × π.ker)
    ((show HasFDerivAt M (fderiv ℝ M 0) (J 0) by
      simpa only [map_zero] using hM.differentiableAt.hasFDerivAt).comp 0 J.hasFDerivAt)
  have hD : Q.comp ((fderiv ℝ M 0).comp J) =
      L.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ E π.ker) := by
    apply ContinuousLinearMap.ext
    intro p
    change Q (fderiv ℝ M 0 (J p)) = L p.2
    rw [hJ, map_add, map_add, hker, zero_add, hcomp]
  rw [hD] at hDF
  obtain ⟨H, hH₀, hH, hDH, hsol, huniq⟩ :=
    exists_analytic_implicitGraph (fun p => Q (B p)) L hF (by rw [hB₀, map_zero]) hDF
  let V (b : E) := I b + (H b).val
  have hV₀ : V 0 = 0 := by simp [V, hH₀]
  have hdV := I.hasFDerivAt.add (π.ker.subtypeL.hasFDerivAt.comp 0 hDH)
  have hV : AnalyticAt ℝ V 0 := (I.analyticAt 0).add ((π.ker.subtypeL.analyticAt _).comp hH)
  have hsplit : Tendsto (fun s => (π s, R s)) (𝓝 0) (𝓝 (0 : E × π.ker)) :=
    (π.continuous.tendsto' 0 0 (map_zero π)).prodMk_nhds (R.continuous.tendsto' 0 0 (map_zero R))
  have hsV (s : S) : R s = H (π s) ↔ s = V (π s) := by
    constructor
    · intro hs
      change s = I (π s) + (H (π s)).val
      rw [← hs, hR]
      abel
    · intro hs
      apply Subtype.ext
      change s - I (π s) = (H (π s)).val
      calc
        s - I (π s) = (I (π s) + (H (π s)).val) - I (π s) := congrArg (· - I (π s)) hs
        _ = _ := by abel
  have hun : ∀ᶠ s in 𝓝 0, Q (M s) = 0 ↔ s = V (π s) := by
    filter_upwards [hsplit.eventually huniq] with s hs
    simpa only [B, hJR, hsV] using hs
  refine ⟨V, ⟨hV₀, hV, ?_, ?_, hsol, hun⟩, ?_⟩
  · have hf : (⇑I + ⇑π.ker.subtypeL ∘ H) = V := funext fun _ => rfl
    simpa only [hf, ContinuousLinearMap.comp_zero, add_zero] using hdV
  · intro b
    change π (I b + (H b).val) = b
    rw [map_add, hπ, show π (H b).val = 0 from (H b).property, add_zero]
  · intro hc
    have hcurves : ∀ v : E, ∃ (b : ℝ → E) (w : ℝ → π.ker),
        b 0 = 0 ∧ HasDerivAt b v 0 ∧ Tendsto w (𝓝 0) (𝓝 0) ∧
        ∀ᶠ t in 𝓝 0, B (b t, w t) = 0 := by
      intro v
      obtain ⟨w, hw, hπ₀, hd, hz⟩ := hc v
      refine ⟨fun t => π (w t), fun t => R (w t), hπ₀, hd,
        (R.continuous.tendsto' 0 0 (map_zero R)).comp hw, ?_⟩
      simpa only [B, hJR] using hz
    refine ⟨eventually_zero_on_implicit_graph_of_curves Q hB hH hH₀ huniq hcurves, ?_⟩
    filter_upwards [hsplit.eventually
      (eventually_zero_iff_eq_implicit_graph_of_curves Q hB hH hH₀ huniq hcurves)] with s hs
    simpa only [B, hJR, hsV] using hs

/-- A bijective complementary derivative between the Banach complements has a
bounded inverse, so it gives the same normalized graph and uniqueness. -/
theorem exists_normalizedProjectedGraph_of_bijective
    [CompleteSpace E] [CompleteSpace S] [CompleteSpace Y]
    (π : S →L[ℝ] E) (I : E →L[ℝ] S) (hπ : ∀ b, π (I b) = b)
    (M : S → T) (Q : T →L[ℝ] Y) (hM : AnalyticAt ℝ M 0) (hM₀ : M 0 = 0)
    (hker : ∀ b, Q (fderiv ℝ M 0 (I b)) = 0)
    (hbij : Function.Bijective ((Q.comp (fderiv ℝ M 0)).comp π.ker.subtypeL)) :
    ∃ V : E → S, IsNormalizedProjectedGraph π I M Q V ∧
      (HasNormalizedZeroCurves π M →
        (∀ᶠ b in 𝓝 0, M (V b) = 0) ∧
        ∀ᶠ s in 𝓝 0, M s = 0 ↔ s = V (π s)) := by
  have : CompleteSpace π.ker := π.isClosed_ker.completeSpace_coe
  let D : π.ker →L[ℝ] Y := (Q.comp (fderiv ℝ M 0)).comp π.ker.subtypeL
  have hi : D.ker = ⊥ := LinearMap.ker_eq_bot.mpr hbij.1
  have hs : D.range = ⊤ := LinearMap.range_eq_top.mpr hbij.2
  let L := ContinuousLinearEquiv.ofBijective D hi hs
  exact exists_normalizedProjectedGraph π I hπ M Q L hM hM₀ hker (fun _ => rfl)

end Schauder.Analyticity
