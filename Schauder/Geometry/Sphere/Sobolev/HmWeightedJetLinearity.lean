import Schauder.Geometry.Sphere.Jets.HmAllOrderTangentChartJetSmooth

/-! The represented smooth tangent jets are closed under linear combinations. -/

namespace Schauder

open Filter MeasureTheory
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology

theorem hmChartJet_linear_combination (P : LinkAtlas 2 hmSphere)
    (u v : hmSphere → Vec 3)
    (hu : ∀ (i : Fin P.count) (m : ℕ),
      ContDiffOn ℝ m (fun p => u ((P.param i) p)) (P.param i).source)
    (hv : ∀ (i : Fin P.count) (m : ℕ),
      ContDiffOn ℝ m (fun p => v ((P.param i) p)) (P.param i).source)
    (a b : ℝ) (i : Fin P.count) (j : ℕ) {p : Vec 2}
    (hp : p ∈ (P.param i).source) (I : Fin j → Fin 2) :
    hmChartJet (P.param i) (fun θ => a • u θ + b • v θ) j p I =
      a • hmChartJet (P.param i) u j p I + b • hmChartJet (P.param i) v j p I := by
  let x := P.param i
  induction j generalizing p with
  | zero => rfl
  | succ j ih =>
    let J : Fin j → Fin 2 := fun k => I k.succ
    let e : Vec 2 := EuclideanSpace.single (I 0) 1
    let U (q : Vec 2) := hmChartJet x u j q J
    let V (q : Vec 2) := hmChartJet x v j q J
    let W (q : Vec 2) := hmChartJet x (fun θ => a • u θ + b • v θ) j q J
    have hgerm : W =ᶠ[𝓝 p] fun q => a • U q + b • V q := by
      filter_upwards [x.open_source.mem_nhds hp] with q hq
      exact ih hq J
    have hU : DifferentiableAt ℝ U p :=
      ((P.contDiffOn_hmChartJet u hu i j 1 J).contDiffAt
        (x.open_source.mem_nhds hp)).differentiableAt one_ne_zero
    have hV : DifferentiableAt ℝ V p :=
      ((P.contDiffOn_hmChartJet v hv i j 1 J).contDiffAt
        (x.open_source.mem_nhds hp)).differentiableAt one_ne_zero
    have hD : chartPartial (I 0) W p =
        a • chartPartial (I 0) U p + b • chartPartial (I 0) V p := by
      have hd := ((hU.hasFDerivAt.const_smul a).add
        (hV.hasFDerivAt.const_smul b)).congr_of_eventuallyEq hgerm
      change fderiv ℝ W p e = _
      rw [hd.fderiv]
      rfl
    have hproj (X Y : Vec 3) :
        hmTangentProjection (x p) (a • X + b • Y) =
          a • hmTangentProjection (x p) X + b • hmTangentProjection (x p) Y := by
      simp only [hmTangentProjection, inner_add_left, real_inner_smul_left, add_smul,
        mul_smul, smul_sub]
      abel
    let cor (f : (Fin j → Fin 2) → Vec 3) :=
      ∑ k : Fin j, ∑ c : Fin 2, linkChristoffel x p (I 0) (J k) c •
        f (Function.update J k c)
    have hcor (f g : (Fin j → Fin 2) → Vec 3) :
        cor (fun K => a • f K + b • g K) = a • cor f + b • cor g := by
      dsimp only [cor]
      simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum]
      congr 1
      all_goals
        refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))
        exact smul_comm _ _ _
    let F (K : Fin j → Fin 2) := hmChartJet x u j p K
    let G (K : Fin j → Fin 2) := hmChartJet x v j p K
    let H (K : Fin j → Fin 2) := hmChartJet x (fun θ => a • u θ + b • v θ) j p K
    change hmTangentProjection (x p) (chartPartial (I 0) W p) - cor H =
      a • (hmTangentProjection (x p) (chartPartial (I 0) U p) - cor F) +
        b • (hmTangentProjection (x p) (chartPartial (I 0) V p) - cor G)
    have he : H = fun K => a • F K + b • G K := funext (ih hp)
    rw [hD, hproj, he, hcor, smul_sub, smul_sub]
    abel

theorem hmWeightedJet_linear_combination (P : LinkAtlas 2 hmSphere)
    (u v : hmSphere → Vec 3)
    (hu : ∀ (i : Fin P.count) (m : ℕ),
      ContDiffOn ℝ m (fun p => u ((P.param i) p)) (P.param i).source)
    (hv : ∀ (i : Fin P.count) (m : ℕ),
      ContDiffOn ℝ m (fun p => v ((P.param i) p)) (P.param i).source)
    (a b : ℝ) {s : ℕ} (t : LinkJetIndex P s) (p : Vec 2) :
    hmWeightedJet P (fun θ => a • u θ + b • v θ) t p =
      a • hmWeightedJet P u t p + b • hmWeightedJet P v t p := by
  by_cases hp : p ∈ P.integrationCell t.2.1
  · have hlin (r : ℝ) (x y : Vec 3) :
        r • (a • x + b • y) = a • (r • x) + b • (r • y) := by
      rw [smul_add, smul_comm r a, smul_comm r b]
    simp only [hmWeightedJet, Set.indicator_of_mem hp,
      hmChartJet_linear_combination P u v hu hv a b t.2.1 t.1.val hp.1, hlin,
      Finset.sum_add_distrib, Finset.smul_sum]
  · simp only [hmWeightedJet, Set.indicator_of_notMem hp, smul_zero, add_zero]

/-- Jets represented by a single smooth tangent field on the sphere. -/
def hmSmoothTangentJets (P : LinkAtlas 2 hmSphere) (s : ℕ) : Set (LinkJetL2 P s) :=
  {v | ∃ u : hmSphere → Vec 3,
    (∀ θ, ⟪u θ, θ.val⟫_ℝ = 0) ∧
    (∀ (i : Fin P.count) (m : ℕ),
      ContDiffOn ℝ m (fun p => u ((P.param i) p)) (P.param i).source) ∧
    ∀ t : LinkJetIndex P s, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (v t) p = hmWeightedJet P u t p}

theorem span_hmSmoothTangentJets_eq (P : LinkAtlas 2 hmSphere) (s : ℕ) :
    (↑(Submodule.span ℝ (hmSmoothTangentJets P s)) : Set (LinkJetL2 P s)) =
      hmSmoothTangentJets P s := by
  have hzero : (0 : LinkJetL2 P s) ∈ hmSmoothTangentJets P s := by
    let u : hmSphere → Vec 3 := fun _ => 0
    have hs (i : Fin P.count) (m : ℕ) :
        ContDiffOn ℝ m (fun p => u ((P.param i) p)) (P.param i).source :=
      contDiffOn_const
    refine ⟨u, fun θ => inner_zero_left _, hs, fun t => ?_⟩
    rw [PiLp.zero_apply]
    filter_upwards [Lp.coeFn_zero (Vec 3) (2 : ℝ≥0∞) (volume : Measure (Vec 2))] with p hp
    have he : (fun θ => (0 : ℝ) • u θ + 0 • u θ) = u := by
      funext θ
      simp only [u, zero_smul, add_zero]
    have h := hmWeightedJet_linear_combination P u u hs hs 0 0 t p
    have hz := (congrArg (fun w => hmWeightedJet P w t p) he.symm).trans
      (by simpa only [zero_smul, add_zero] using h)
    exact hp.trans hz.symm
  have hlin (x y : LinkJetL2 P s) (hx : x ∈ hmSmoothTangentJets P s)
      (hy : y ∈ hmSmoothTangentJets P s) (a b : ℝ) :
      a • x + b • y ∈ hmSmoothTangentJets P s := by
    obtain ⟨u, hut, hus, hu⟩ := hx
    obtain ⟨v, hvt, hvs, hv⟩ := hy
    refine ⟨fun θ => a • u θ + b • v θ, ?_, ?_, ?_⟩
    · intro θ
      simp only [inner_add_left, real_inner_smul_left, hut θ, hvt θ, mul_zero, add_zero]
    · intro i m
      exact ((hus i m).const_smul a).add ((hvs i m).const_smul b)
    · intro t
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
      filter_upwards [Lp.coeFn_add (a • x t) (b • y t), Lp.coeFn_smul a (x t),
        Lp.coeFn_smul b (y t), hu t, hv t] with p hadd ha hb hpu hpv
      simp only [Pi.add_apply] at hadd
      simp only [Pi.smul_apply] at ha hb
      rw [hadd, ha, hb, hpu, hpv]
      exact (hmWeightedJet_linear_combination P u v hus hvs a b t p).symm
  refine Set.Subset.antisymm (fun x hx => ?_) Submodule.subset_span
  refine Submodule.span_induction (p := fun z _ => z ∈ hmSmoothTangentJets P s)
    (fun _ h => h) hzero ?_ ?_ hx
  · intro x y _ _ hx hy
    simpa only [one_smul] using hlin x y hx hy 1 1
  · intro a x _ hx
    simpa only [zero_smul, add_zero] using hlin x 0 hx hzero a 0

end Schauder
