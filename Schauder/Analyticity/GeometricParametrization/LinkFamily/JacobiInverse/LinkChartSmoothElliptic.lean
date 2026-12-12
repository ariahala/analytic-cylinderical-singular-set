import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkChartHigherSchauder
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkChartHolderComposition

/-! # Interior smoothness for the quasilinear chart equation -/

namespace Schauder.Analyticity

open Metric Set TauCeti.PDE
open scoped ContDiff NNReal

noncomputable section

open private exists_holderOnWith_iteratedFDeriv_succ_of_chartPartials from
  Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkChartHigherSchauder


private theorem exists_holderOnWith_of_compact_local_bounds {E F : Type}
    [PseudoMetricSpace E] [NormedAddCommGroup F] {K : Set E} (hK : IsCompact K)
    {f : E → F} (hf : ContinuousOn f K) {β : ℝ≥0}
    (hlocal : ∀ p ∈ K, ∃ r > 0, ∃ B, HolderOnWith B β f (ball p r)) :
    ∃ B, HolderOnWith B β f K := by
  classical
  choose! R hR B hB using hlocal
  obtain ⟨t, htK, hcover⟩ :=
    hK.elim_nhds_subcover (fun p => ball p (R p)) fun p hp => ball_mem_nhds p (hR p hp)
  obtain ⟨δ, hδ, hδK⟩ := lebesgue_number_lemma_of_metric hK
    (c := fun z : t => ball (z : E) (R z)) (fun _ => isOpen_ball) fun y hy => by
      obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.1 (hcover hy)
      exact mem_iUnion.2 ⟨⟨z, hzt⟩, hyz⟩
  let δ' : ℝ≥0 := ⟨δ, hδ.le⟩
  let C := ∑ z ∈ t, B z
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf
  let M' := M.toNNReal
  have hM' (p : E) (hp : p ∈ K) : ‖f p‖ ≤ M' :=
    (hM p hp).trans (Real.le_coe_toNNReal _)
  have hn : ∀ x ∈ K, ∀ y ∈ K, dist x y < δ' →
      dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (β : ℝ) := by
    intro x hx y _ hxy
    obtain ⟨⟨z, hzt⟩, hz⟩ := hδK x hx
    apply ((hB z (htK z hzt)).mono_const
      (Finset.single_le_sum (f := B) (fun _ _ => bot_le) hzt)).dist_le
    · exact hz (mem_ball_self hδ)
    · exact hz (mem_ball.2 (by rw [dist_comm]; exact hxy))
  have hd : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) ≤ ((2 * M' : ℝ≥0) : ℝ) := by
    intro x hx y hy
    refine (dist_le_norm_add_norm _ _).trans ?_
    push_cast
    linarith [hM' x hx, hM' y hy]
  exact ⟨_, HolderOnWith.of_dist_lt_of_dist_le (by exact_mod_cast hδ) hn hd⟩

namespace HasLocalHolderJet

theorem of_locally {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U)
    {f : E → F} {β : ℝ≥0} {n : ℕ}
    (hlocal : ∀ p ∈ U, ∃ r > 0, ContDiffOn ℝ n f (ball p r) ∧
      ∃ B, HolderOnWith B β (iteratedFDeriv ℝ n f) (ball p r)) :
    HasLocalHolderJet β n U f := by
  have hc : ContDiffOn ℝ n f U := by
    intro p hp
    obtain ⟨r, hr, hC, _⟩ := hlocal p hp
    exact (hC.contDiffAt (ball_mem_nhds p hr)).contDiffWithinAt
  refine ⟨hc, fun K hKU hK => ?_⟩
  have hcurve : ContinuousOn (iteratedFDeriv ℝ n f) K := fun p hp =>
    ((hc.contDiffAt (hU.mem_nhds (hKU hp))).continuousAt_iteratedFDeriv le_rfl).continuousWithinAt
  exact exists_holderOnWith_of_compact_local_bounds hK hcurve fun p hp => by
      obtain ⟨r, hr, _, hB⟩ := hlocal p (hKU hp)
      exact ⟨r, hr, hB⟩

theorem chartPartial {l : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (Vec l)} (hU : IsOpen U) {f : Vec l → F} {β : ℝ≥0} {n : ℕ}
    (hf : HasLocalHolderJet β (n + 1) U f) (k : Fin l) :
    HasLocalHolderJet β n U (Schauder.chartPartial k f) :=
  (hf.fderiv hU).linear_comp hU
    (ContinuousLinearMap.apply ℝ F (EuclideanSpace.single k 1))

theorem succ_of_chartPartials {l d n : ℕ} {U : Set (Vec l)} (hU : IsOpen U)
    {u : Vec l → Vec d} (hu : DifferentiableOn ℝ u U) {β : ℝ≥0}
    (hparts : ∀ k : Fin l, HasLocalHolderJet β n U (Schauder.chartPartial k u)) :
    HasLocalHolderJet β (n + 1) U u := by
  have hC : ContDiffOn ℝ (n + 1 : ℕ) u U := by
    apply contDiffOn_succ_of_chartPartial_coordinates hU hu n
    intro j k
    let P : Vec d →L[ℝ] ℝ := EuclideanSpace.proj j
    apply (P.contDiff.comp_contDiffOn (hparts k).1).congr
    intro p hp
    have hd := (hu p hp).differentiableAt (hU.mem_nhds hp)
    exact congrArg (fun D : Vec l →L[ℝ] ℝ => D (EuclideanSpace.single k 1))
      (P.fderiv_comp_left hd)
  exact ⟨hC, fun K hKU hK => exists_holderOnWith_iteratedFDeriv_succ_of_chartPartials
    hU hKU hC (fun k => (hparts k).2 K hKU hK)⟩

end HasLocalHolderJet

set_option maxHeartbeats 1300000 in
/-- Linear interior higher regularity, proved by repeatedly differentiating
the classical equation after the initial difference-quotient gain. Each
new derivative keeps the original Hölder exponent. -/
theorem hasLocalHolderJet_of_elliptic_chart_equation {l d : ℕ} {U : Set (Vec (l + 1))}
    (hU : IsOpen U) {β : ℝ≥0} (hβ : 0 < β) (hβ₁ : β < 1)
    {a : Fin (l + 1) → Fin (l + 1) → Vec (l + 1) → ℝ} {lam Λ : ℝ}
    (hell : UniformlyEllipticOn U (fun p => Matrix.of fun i j => a i j p) lam Λ) (n : ℕ) :
    ∀ {u F : Vec (l + 1) → Vec d}, HasLocalHolderJet β 2 U u →
      (∀ i j, HasLocalHolderJet β n U (a i j)) → HasLocalHolderJet β n U F →
      (∀ p ∈ U, ∑ i, ∑ j, a i j p • chartPartial i (chartPartial j u) p = F p) →
      HasLocalHolderJet β (n + 2) U u := by
  induction n with
  | zero => intro u F hu; exact fun _ _ _ => hu
  | succ n ih =>
    intro u F hu ha hF heq
    cases n with
    | zero =>
      apply HasLocalHolderJet.of_locally hU
      intro p hp
      obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
      let r := R / 4
      have hr : 0 < r := by dsimp [r]; positivity
      have h4 : ball p (4 * r) ⊆ U := by rwa [show 4 * r = R by dsimp [r]; ring]
      have h3 : closedBall p (3 * r) ⊆ U := (closedBall_subset_ball (by linarith)).trans h4
      have h2 : ball p (2 * r) ⊆ U := (ball_subset_ball (by linarith : 2 * r ≤ 4 * r)).trans h4
      have hK := isCompact_closedBall p (3 * r)
      obtain ⟨H, hH⟩ := hu.2 _ h3 hK
      have hDa (i j : Fin (l + 1)) :
          ∃ B, HolderOnWith B β (fderiv ℝ (a i j)) (closedBall p (3 * r)) := by
        obtain ⟨B, hB⟩ := ((ha i j).fderiv hU).2 _ h3 hK
        exact ⟨B, TauCeti.holderOnWith_iteratedFDeriv_zero_iff.mp hB⟩
      have hDF : ∃ B, HolderOnWith B β (fderiv ℝ F) (closedBall p (3 * r)) := by
        obtain ⟨B, hB⟩ := (hF.fderiv hU).2 _ h3 hK
        exact ⟨B, TauCeti.holderOnWith_iteratedFDeriv_zero_iff.mp hB⟩
      have h := contDiffOn_three_and_holderOnWith_of_elliptic_chart_equation hr hβ hβ₁
        (hu.1.mono h4) (fun i j => (ha i j).1.mono h4) (hF.1.mono h4)
        hH hDa hDF (fun q hq => heq q (h3 hq)) (hell.mono_set h2)
      exact ⟨r / 2, half_pos hr, h.1, h.2⟩
    | succ m =>
      have ha' (i j : Fin (l + 1)) := (ha i j).of_le hU hβ₁.le (Nat.le_succ (m + 1))
      have hF' := hF.of_le hU hβ₁.le (Nat.le_succ (m + 1))
      have hu' := ih hu ha' hF' heq
      have hu3 : ContDiffOn ℝ 3 u U := hu'.1.of_le (by exact_mod_cast (show 3 ≤ m + 3 by omega))
      have ha₁ (i j : Fin (l + 1)) : ContDiffOn ℝ 1 (a i j) U :=
        (ha i j).1.of_le (by exact_mod_cast (show 1 ≤ m + 2 by omega))
      apply HasLocalHolderJet.succ_of_chartPartials hU (hu.1.differentiableOn (by decide))
      intro k
      let Fk (p : Vec (l + 1)) := chartPartial k F p -
        ∑ i, ∑ j, chartPartial k (a i j) p • chartPartial i (chartPartial j u) p
      have hFk : HasLocalHolderJet β (m + 1) U Fk := by
        apply (hF.chartPartial hU k).sub _ hU
        apply HasLocalHolderJet.sum _ _ hU hβ₁.le
        intro i _
        apply HasLocalHolderJet.sum _ _ hU hβ₁.le
        intro j _
        exact ((ha i j).chartPartial hU k).smul
          ((hu'.chartPartial hU j).chartPartial hU i) hU hβ hβ₁.le
      exact ih ((hu'.chartPartial hU k).of_le hU hβ₁.le
          (show 2 ≤ m + 2 by omega)) ha' hFk
        (fun p hp => chartPartial_satisfies_differentiated_chart_equation hU hu3 ha₁ heq k p hp)


set_option maxHeartbeats 1300000 in
/-- Finite higher Hölder regularity for a scalar-principal chart system
with first- and zeroth-order couplings. The coefficients and datum need
Hölder jets only up to the requested order. -/
theorem hasLocalHolderJet_of_elliptic_chart_equation_with_lower_order {l d : ℕ}
    {U : Set (Vec (l + 1))} (hU : IsOpen U) {β : ℝ≥0} (hβ : 0 < β) (hβ₁ : β < 1)
    {a : Fin (l + 1) → Fin (l + 1) → Vec (l + 1) → ℝ} {lam Λ : ℝ}
    (hell : UniformlyEllipticOn U (fun p => Matrix.of fun i j => a i j p) lam Λ) (n : ℕ) :
    ∀ {u F : Vec (l + 1) → Vec d}
      {b : Vec (l + 1) → (Vec (l + 1) →L[ℝ] Vec d) →L[ℝ] Vec d}
      {c : Vec (l + 1) → Vec d →L[ℝ] Vec d},
      HasLocalHolderJet β 2 U u →
      (∀ i j, HasLocalHolderJet β n U (a i j)) →
      HasLocalHolderJet β n U b → HasLocalHolderJet β n U c → HasLocalHolderJet β n U F →
      (∀ p ∈ U, (∑ i, ∑ j, a i j p • chartPartial i (chartPartial j u) p) +
        b p (fderiv ℝ u p) + c p (u p) = F p) →
      HasLocalHolderJet β (n + 2) U u := by
  induction n with
  | zero => intro u F b c hu; exact fun _ _ _ _ _ => hu
  | succ n ih =>
    intro u F b c hu ha hb hc hF heq
    have hu' := ih hu
      (fun i j => (ha i j).of_le hU hβ₁.le n.le_succ)
      (hb.of_le hU hβ₁.le n.le_succ) (hc.of_le hU hβ₁.le n.le_succ)
      (hF.of_le hU hβ₁.le n.le_succ) heq
    let B := Vec (l + 1) →L[ℝ] Vec d
    let Bapp (w : (B →L[ℝ] Vec d) × B) : Vec d := w.1 w.2
    let Capp (w : (Vec d →L[ℝ] Vec d) × Vec d) : Vec d := w.1 w.2
    have hBs : ContDiff ℝ ∞ Bapp := contDiff_fst.clm_apply contDiff_snd
    have hCs : ContDiff ℝ ∞ Capp := contDiff_fst.clm_apply contDiff_snd
    have hBu : HasLocalHolderJet β (n + 1) U (fun p => b p (fderiv ℝ u p)) :=
      (hb.prodMk (hu'.fderiv hU) hU).comp_smooth (g := Bapp) hU hβ hβ₁.le
        (fun _ _ => hBs.contDiffAt)
    have hCu : HasLocalHolderJet β (n + 1) U (fun p => c p (u p)) :=
      (hc.prodMk (hu'.of_le hU hβ₁.le (Nat.le_succ (n + 1))) hU).comp_smooth
        (g := Capp) hU hβ hβ₁.le (fun _ _ => hCs.contDiffAt)
    exact hasLocalHolderJet_of_elliptic_chart_equation hU hβ hβ₁ hell (n + 1) hu ha
      (hF.sub (hBu.add hCu hU) hU) (fun p hp => eq_sub_iff_add_eq.mpr (by
        rw [← add_assoc]
        exact heq p hp))

/-- The scalar-principal quasilinear chart equation is smooth in the
interior when its coefficient and forcing are smooth functions of the
base point, the height, and its first derivative. -/
theorem contDiffOn_infty_of_quasilinear_chart_equation {l d : ℕ} {U : Set (Vec (l + 1))}
    (hU : IsOpen U) {β : ℝ≥0} (hβ : 0 < β) (hβ₁ : β < 1)
    {u : Vec (l + 1) → Vec d} (hu : HasLocalHolderJet β 2 U u)
    {a : Fin (l + 1) → Fin (l + 1) → (Vec (l + 1) × Vec d × (Vec (l + 1) →L[ℝ] Vec d)) → ℝ}
    {F : (Vec (l + 1) × Vec d × (Vec (l + 1) →L[ℝ] Vec d)) → Vec d}
    {lam Λ : ℝ} :
    let J (p : Vec (l + 1)) := (p, u p, fderiv ℝ u p)
    (∀ i j p, p ∈ U → ContDiffAt ℝ ∞ (a i j) (J p)) →
    (∀ p ∈ U, ContDiffAt ℝ ∞ F (J p)) →
    (∀ p ∈ U, ∑ i, ∑ j, a i j (J p) • chartPartial i (chartPartial j u) p = F (J p)) →
    UniformlyEllipticOn U (fun p => Matrix.of fun i j => a i j (J p)) lam Λ →
    ContDiffOn ℝ ∞ u U := by
  intro J ha hF heq hell
  have hreg (n : ℕ) : HasLocalHolderJet β (n + 2) U u := by
    induction n with
    | zero => exact hu
    | succ n ih =>
      have hid : HasLocalHolderJet β (n + 1) U (id : Vec (l + 1) → Vec (l + 1)) :=
        HasLocalHolderJet.of_succ contDiffOn_id hU hβ₁.le
      have hJ : HasLocalHolderJet β (n + 1) U J := hid.prodMk
        ((ih.of_le hU hβ₁.le (Nat.le_succ (n + 1))).prodMk (ih.fderiv hU) hU) hU
      exact hasLocalHolderJet_of_elliptic_chart_equation hU hβ hβ₁ hell (n + 1) hu
        (fun i j => hJ.comp_smooth hU hβ hβ₁.le (ha i j))
        (hJ.comp_smooth hU hβ hβ₁.le hF) heq
  exact contDiffOn_infty.mpr fun n => (hreg n).1.of_le (by exact_mod_cast (show n ≤ n + 2 by omega))

end

end Schauder.Analyticity
