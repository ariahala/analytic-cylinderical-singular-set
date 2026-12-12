import Schauder.Geometry.Link.Jets.LinkAllOrderFrameJetDescent
import Schauder.Geometry.Link.Sobolev.LinkFrameComponentNormPushforward

namespace Schauder

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

variable {l d s : ℕ} {Γ : Set (Vec d)}

theorem LinkAtlas.exists_norm_sq_smoothLinkJet_eq_lintegral_pushforward
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (u : SmoothNormalSection A) (v : LinkJetL2 A s)
    (hv : ∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (v t) p = weightedJetComponent A u t p) :
    let μ : Measure Γ := ∑ i : Fin A.count,
      Measure.map (fun p : Vec l => (A.param i) p)
        (((volume : Measure (Vec l)).restrict (A.integrationCell i)).withDensity
          (fun p => ENNReal.ofReal (Real.sqrt (linkChartMetric (A.param i) p).det)))
    ∃ F : (j : Fin (s + 1)) → (Fin j.val → Fin d) → Γ → Vec d,
      (∀ j a, Continuous (F j a)) ∧
      (∀ j a (i : Fin A.count) (p : Vec l), p ∈ (A.param i).source →
        F j a ((A.param i) p) = linkFrameJet (A.param i) u.val j.val a p) ∧
      ENNReal.ofReal (‖v‖ ^ 2) =
        ∑ j : Fin (s + 1), ∑ a : Fin j.val → Fin d,
          ∫⁻ θ, ENNReal.ofReal (‖F j a θ‖ ^ 2) ∂μ := by
  classical
  intro μ
  have hdesc (j : Fin (s + 1)) (a : Fin j.val → Fin d) :=
    A.exists_continuous_linkFrameJet_all_orders hsphere u j.val a
  let F (j : Fin (s + 1)) (a : Fin j.val → Fin d) : Γ → Vec d :=
    (hdesc j a).choose
  have hcont (j : Fin (s + 1)) (a : Fin j.val → Fin d) :
      Continuous (F j a) :=
    (hdesc j a).choose_spec.1
  have hchart (j : Fin (s + 1)) (a : Fin j.val → Fin d)
      (i : Fin A.count) (p : Vec l) (hp : p ∈ (A.param i).source) :
      F j a ((A.param i) p) = linkFrameJet (A.param i) u.val j.val a p :=
    (hdesc j a).choose_spec.2 i p hp
  refine ⟨F, hcont, hchart, ?_⟩
  let W (j : Fin (s + 1)) (a : Fin j.val → Fin d) (i : Fin A.count) : ℝ :=
    ‖v ⟨j, (i, a)⟩‖ ^ 2
  have hW (j : Fin (s + 1)) (a : Fin j.val → Fin d) (i : Fin A.count) :
      0 ≤ W j a i :=
    sq_nonneg _
  have hnorm : ‖v‖ ^ 2 =
      ∑ j : Fin (s + 1), ∑ a : Fin j.val → Fin d, ∑ i : Fin A.count, W j a i := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sigma]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (∑ i : Fin A.count, ∑ a : Fin j.val → Fin d, W j a i) =
      ∑ a : Fin j.val → Fin d, ∑ i : Fin A.count, W j a i
    exact Finset.sum_comm
  have hofReal {ι : Type} (I : Finset ι) (f : ι → ℝ)
      (hf : ∀ i ∈ I, 0 ≤ f i) :
      ENNReal.ofReal (∑ i ∈ I, f i) = ∑ i ∈ I, ENNReal.ofReal (f i) := by
    induction I using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, ENNReal.ofReal_zero]
    | insert i I hi ih =>
      have htail : ∀ k ∈ I, 0 ≤ f k :=
        fun k hk => hf k (Finset.mem_insert_of_mem hk)
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        ENNReal.ofReal_add (hf i (Finset.mem_insert_self i I)) (Finset.sum_nonneg htail),
        ih htail]
  calc
    ENNReal.ofReal (‖v‖ ^ 2) =
        ∑ j : Fin (s + 1),
          ENNReal.ofReal (∑ a : Fin j.val → Fin d, ∑ i : Fin A.count, W j a i) := by
      rw [hnorm]
      exact hofReal Finset.univ _ fun j _ =>
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun i _ => hW j a i
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hofReal Finset.univ (fun a => ∑ i : Fin A.count, W j a i)
        (fun a _ => Finset.sum_nonneg fun i _ => hW j a i)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hofReal Finset.univ (W j a) (fun i _ => hW j a i)]
      exact A.sum_sq_frameJet_component_eq_lintegral_pushforward
        u v hv j a (F j a) (hcont j a) (hchart j a)

end

end Schauder
