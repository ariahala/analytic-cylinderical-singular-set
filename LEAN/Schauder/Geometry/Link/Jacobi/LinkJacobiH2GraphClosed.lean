import Schauder.Geometry.Link.Jacobi.LinkJacobiFullChartGraph
import Schauder.Geometry.Link.Sobolev.LinkSobolevRestriction
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Sequences

namespace Schauder

open Filter MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Topology

private theorem continuous_jacobiGraphComponent {l d s : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (j : ℕ) (hj : j ≤ s) (i : Fin A.count)
    (a : Fin j → Fin d) :
    Continuous (fun u : LinkSobolev A s => linkJetComponent A u j hj i a) := by
  let t : LinkJetIndex A s := ⟨⟨j, Nat.lt_succ_of_le hj⟩, (i, a)⟩
  change Continuous (fun u : LinkSobolev A s => u.val t)
  have ht : Continuous (fun v : LinkJetL2 A s => v t) := by
    apply PiLp.continuous_apply
  exact ht.comp continuous_subtype_val

/-- A convergent sequence of stored components has a pointwise a.e. subsequence. -/
private theorem jacobiGraphComponent_subseq {l d : ℕ}
    {f : ℕ → Lp (Vec d) 2 (volume : Measure (Vec l))}
    {g : Lp (Vec d) 2 (volume : Measure (Vec l))}
    (h : Tendsto f atTop (𝓝 g)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ p ∂(volume : Measure (Vec l)),
        Tendsto (fun n => f (σ n) p) atTop (𝓝 (g p)) := by
  have hp : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hp' : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hm : TendstoInMeasure (volume : Measure (Vec l))
      (fun n p => f n p) atTop (fun p => g p) := by
    first
    | exact tendstoInMeasure_of_tendsto_Lp hp h
    | exact tendstoInMeasure_of_tendsto_Lp hp hp' h
    | exact Lp.tendstoInMeasure_of_tendsto hp h
    | exact Lp.tendstoInMeasure_of_tendsto hp hp' h
    | exact Lp.tendstoInMeasure_of_tendsto h
    | have hc : Continuous (fun u : Lp (Vec d) 2 (volume : Measure (Vec l)) =>
          edist u g) :=
        continuous_id.edist continuous_const
      have he : Tendsto (fun n => eLpNorm (⇑(f n) - ⇑g) 2
          (volume : Measure (Vec l))) atTop (𝓝 0) := by
        have hd : Tendsto (fun n => edist (f n) g) atTop (𝓝 (edist g g)) :=
          (hc.tendsto g).comp h
        rw [edist_self] at hd
        simpa only [Lp.edist_def] using hd
      have hf (n : ℕ) : AEStronglyMeasurable (f n) (volume : Measure (Vec l)) :=
        Lp.aestronglyMeasurable (f n)
      have hg : AEStronglyMeasurable g (volume : Measure (Vec l)) :=
        Lp.aestronglyMeasurable g
      apply tendstoInMeasure_of_tendsto_eLpNorm <;> solve_by_elim
  exact hm.exists_seq_tendsto_ae

/-- Refining a subsequence for one more component preserves the earlier limits. -/
private theorem jacobiGraphComponents_subseq {l d : ℕ} {ι : Type*}
    (S : Finset ι) (f : ℕ → ι → Lp (Vec d) 2 (volume : Measure (Vec l)))
    (g : ι → Lp (Vec d) 2 (volume : Measure (Vec l)))
    (h : ∀ j, Tendsto (fun n => f n j) atTop (𝓝 (g j))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ p ∂(volume : Measure (Vec l)), ∀ j ∈ S,
        Tendsto (fun n => f (σ n) j p) atTop (𝓝 (g j p)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨id, strictMono_id, Eventually.of_forall fun p j hj => ?_⟩
    exact (Finset.notMem_empty j hj).elim
  | @insert j S hj ih =>
    obtain ⟨σ, hσ, hσae⟩ := ih
    obtain ⟨τ, hτ, hτae⟩ :=
      jacobiGraphComponent_subseq ((h j).comp hσ.tendsto_atTop)
    refine ⟨σ ∘ τ, hσ.comp hτ, ?_⟩
    filter_upwards [hσae, hτae] with p hprev hnew
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hnew
    · exact (hprev a ha).comp hτ.tendsto_atTop

/-- The order-two to order-zero Jacobi graph is closed in the product Sobolev topology. -/
theorem isClosed_linkJacobiGraph_two_zero {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (shift : ℝ) :
    IsClosed {uv : LinkSobolev A 2 × LinkSobolev A 0 |
      has_jacobi_value A shift (le_refl 2) uv.1 uv.2} := by
  classical
  apply IsSeqClosed.isClosed
  intro z w hz hw
  change has_jacobi_value A shift (le_refl 2) w.1 w.2
  intro i
  -- The chart components are the two values and the diagonal second jets.
  let F (uv : LinkSobolev A 2 × LinkSobolev A 0) :
      Option (Option (Fin d)) → Lp (Vec d) 2 (volume : Measure (Vec l)) :=
    fun j => match j with
    | none => linkJetComponent A uv.1 0 (Nat.zero_le 2) i Fin.elim0
    | some none => linkJetComponent A uv.2 0 (le_refl 0) i Fin.elim0
    | some (some a) => linkJetComponent A uv.1 2 (le_refl 2) i (fun _ => a)
  have hF (j : Option (Option (Fin d))) : Continuous (fun uv => F uv j) := by
    cases j with
    | none =>
      exact (continuous_jacobiGraphComponent A 0 (Nat.zero_le 2) i
        Fin.elim0).comp continuous_fst
    | some j =>
      cases j with
      | none =>
        exact (continuous_jacobiGraphComponent A 0 (le_refl 0) i
          Fin.elim0).comp continuous_snd
      | some a =>
        exact (continuous_jacobiGraphComponent A 2 (le_refl 2) i
          (fun _ => a)).comp continuous_fst
  obtain ⟨σ, _, hσae⟩ := jacobiGraphComponents_subseq Finset.univ
    (fun n => F (z n)) (F w) (fun j => ((hF j).tendsto w).comp hw)
  have hgraph (n : ℕ) :
      has_jacobi_value A shift (le_refl 2) (z (σ n)).1 (z (σ n)).2 :=
    hz (σ n)
  have hgraphs := ae_all_iff.mpr (fun n : ℕ => hgraph n i)
  filter_upwards [hσae, hgraphs] with p hconv hident
  intro hp
  let U := fun uv => F uv none p
  let V := fun uv => F uv (some none) p
  let D := fun uv (a : Fin d) => F uv (some (some a)) p
  let B := fun a b : Fin d => linkSecondFormFrame A i ⟨p, hp.1⟩ a b
  let P := fun uv => ∑ a : Fin d, ∑ b : Fin d, ⟪B a b, U uv⟫_ℝ • B a b
  let R := fun uv => -(∑ a : Fin d, D uv a) - P uv - shift • U uv
  have hU : Tendsto (fun n => U (z (σ n))) atTop (𝓝 (U w)) :=
    hconv none (Finset.mem_univ _)
  have hV : Tendsto (fun n => V (z (σ n))) atTop (𝓝 (V w)) :=
    hconv (some none) (Finset.mem_univ _)
  have hD : Tendsto (fun n => ∑ a : Fin d, D (z (σ n)) a) atTop
      (𝓝 (∑ a : Fin d, D w a)) := by
    first | apply tendsto_finsetSum | apply tendsto_finset_sum
    intro a _
    exact hconv (some (some a)) (Finset.mem_univ _)
  have hP : Tendsto (fun n => P (z (σ n))) atTop (𝓝 (P w)) := by
    dsimp only [P]
    first | apply tendsto_finsetSum | apply tendsto_finset_sum
    intro a _
    first | apply tendsto_finsetSum | apply tendsto_finset_sum
    intro b _
    have hinner : Continuous (fun x : Vec d => ⟪B a b, x⟫_ℝ) :=
      continuous_const.inner continuous_id
    exact ((hinner.tendsto (U w)).comp hU).smul tendsto_const_nhds
  have hR : Tendsto (fun n => R (z (σ n))) atTop (𝓝 (R w)) :=
    (hD.neg.sub hP).sub (tendsto_const_nhds.smul hU)
  have heq (n : ℕ) : V (z (σ n)) = R (z (σ n)) := hident n hp
  have hVR : Tendsto (fun n => V (z (σ n))) atTop (𝓝 (R w)) :=
    hR.congr' (Eventually.of_forall fun n => (heq n).symm)
  exact tendsto_nhds_unique hV hVR

end Schauder
