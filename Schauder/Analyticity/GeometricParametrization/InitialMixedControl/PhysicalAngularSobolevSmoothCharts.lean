import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.AnnularPhysicalSobolevJets
import Schauder.Analyticity.Foundations.MixedWeightedSpaces.MixedAngularSobolevRealization
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.NormalizedAngularSobolevRealization
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.PhysicalAngularSobolevDerivatives
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonFrozenTangentParameterJets
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonHorizontalModelJets
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-! # Angular regularity of all weighted base jets -/

namespace Schauder.Analyticity

open Set Metric Filter
open scoped BigOperators ContDiff Topology

open private contDiffAt_spatialJet from Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonHorizontalModelJets
open private compact_parameter_spatialJet_bound from Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonFrozenTangentParameterJets
open private multilinear_bound_of_unit_tuples from Schauder.Analyticity.Foundations.MixedWeightedSpaces.MixedAngularSobolevRealization

variable {d l n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {q : Point n → C(Γ,Vec d)} {U : Set (Point n)}

omit [CompactSpace Γ] in
/-- Joint smoothness in a physical base and an angular chart is preserved by
taking any weighted derivative in the base variable. -/
theorem contDiffOn_weightedAngularHeightJet_chart (hU : IsOpen U) (i : Fin A.count)
    (hjoint : ContDiffOn ℝ ∞ (fun z : Point n × Vec l => q z.1 (A.param i z.2))
      (U ×ˢ (A.param i).source)) (j : ℕ) :
    ContDiffOn ℝ ∞ (fun z : Point n × Vec l => weightedAngularHeightJet q 0 j z.1 (A.param i z.2))
      (U ×ˢ (A.param i).source) := by
  let F (z : Vec l × Point n) := q z.2 (A.param i z.1)
  let swap : Vec l × Point n → Point n × Vec l := Prod.swap
  have hswap : ContDiff ℝ ∞ swap := contDiff_snd.prodMk contDiff_fst
  have hF : ContDiffOn ℝ ∞ F ((A.param i).source ×ˢ U) :=
    hjoint.comp hswap.contDiffOn (fun a ha => ⟨ha.2,ha.1⟩)
  let J (z : Vec l × Point n) := iteratedFDeriv ℝ j (fun p => F (z.1,p)) z.2
  let swap' : Point n × Vec l → Vec l × Point n := Prod.swap
  have hswap' : ContDiff ℝ ∞ swap' := contDiff_snd.prodMk contDiff_fst
  have hr : ContDiff ℝ ∞ (fun z : Point n × Vec l => z.1.1 ^ j) :=
    (contDiff_fst.comp contDiff_fst).pow j
  intro z hz
  have hz' : swap' z ∈ (A.param i).source ×ˢ U := ⟨hz.2,hz.1⟩
  have hJ : ContDiffAt ℝ ∞ J (swap' z) := contDiffAt_spatialJet F (swap' z)
    (hF.contDiffAt (((A.param i).open_source.prod hU).mem_nhds hz')) j
  have h := (hr.contDiffAt (x := z)).smul (hJ.comp z hswap'.contDiffAt)
  change ContDiffAt ℝ ∞ (fun w : Point n × Vec l => w.1.1^j • J (swap' w)) z at h
  simpa only [weightedAngularHeightJet, ContinuousMap.zero_apply, sub_zero, F, J, swap',
    Prod.swap, Function.comp_apply] using h.contDiffWithinAt

/-- At any finite base order, each directional value of the weighted jet of
the physical height has a smooth normal representative on the full link. -/
theorem AnnularChartCover.exists_weightedAngularHeightJet_section_of_jointSmooth
    (C : AnnularChartCover A) (hU : IsOpen U) (hbase : ContDiffOn ℝ ∞ q U)
    (hnormal : ∀ p ∈ U, ∀ θ, q p θ ∈ sphericalNormalFiber Γ θ)
    (hjoint : ∀ i, ContDiffOn ℝ ∞ (fun z : Point n × Vec l => q z.1 (A.param i z.2))
      (U ×ˢ (A.param i).source))
    {p : Point n} (hp : p ∈ U) (j : ℕ) (e : Fin j → Point n) :
    ∃ u : SmoothNormalSection A, (fun θ => (u.val θ).val) = fun θ => weightedAngularHeightJet q 0 j p θ e := by
  apply C.exists_realizedSmoothNormalSection
  · intro θ
    have hq : ContDiffAt ℝ ∞ (fun z => q z θ) p :=
      (ContinuousMap.evalCLM ℝ θ : C(Γ,Vec d) →L[ℝ] Vec d).contDiff.contDiffAt.comp p
        (hbase.contDiffAt (hU.mem_nhds hp))
    apply weightedAngularHeightJet_mem q 0 j p θ e
    · simpa only [ContinuousMap.zero_apply,sub_zero] using hq
    · filter_upwards [hU.mem_nhds hp] with p' hp'
      simpa only [ContinuousMap.zero_apply,sub_zero] using hnormal p' hp' θ
  · intro b x hx
    let i := C.index b
    have hxs : x ∈ (A.param i).source :=
      (C.good b).2 (closedBall_subset_closedBall (by linarith only [(C.good b).1]) hx)
    have hz : (p,x) ∈ U ×ˢ (A.param i).source := ⟨hp,hxs⟩
    have hJ := (contDiffOn_weightedAngularHeightJet_chart hU i (hjoint i) j).contDiffAt
      ((hU.prod (A.param i).open_source).mem_nhds hz)
    have hh : ContDiffAt ℝ ∞ (fun x' : Vec l => (p,x')) x := contDiffAt_const.prodMk contDiffAt_id
    let V := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Point n) (Vec d) e
    exact V.contDiff.contDiffAt.comp x (hJ.comp x hh)

omit [CompactSpace Γ] in
private theorem chart_derivative_difference_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : AnnularChartCover A)
    (F : Fin C.count → Point n × Vec l → E) (hU : IsOpen U)
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) (U ×ˢ (A.param (C.index i)).source))
    {p₀ : Point n} {ρ : ℝ} (hρU : closedBall p₀ ρ ⊆ U) :
    ∃ B : ℕ → ℝ, (∀ m, 0 ≤ B m) ∧
      ∀ m {p p' : Point n}, p ∈ closedBall p₀ ρ → p' ∈ closedBall p₀ ρ →
      ∀ i x, x ∈ closedBall (C.center i) (C.radius i) →
        ‖iteratedFDeriv ℝ m (fun z => F i (p,z) - F i (p',z)) x‖ ≤ B m * ‖p-p'‖ := by
  let W (i : Fin C.count) (p : Point n) (x : Vec l) := F i (p₀+p,x)
  have hsub (i : Fin C.count) : closedBall (C.center i) (C.radius i) ⊆ (A.param (C.index i)).source :=
    (closedBall_subset_closedBall (by linarith only [(C.good i).1])).trans (C.good i).2
  have hp0 (p : Point n) (hp : p ∈ closedBall 0 ρ) : p₀+p ∈ U := by
    apply hρU
    simpa only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero] using hp
  have hW (i : Fin C.count) (p : Point n) (hp : p ∈ closedBall 0 ρ) (x : Vec l)
      (hx : x ∈ closedBall (C.center i) (C.radius i)) :
      ContDiffAt ℝ ∞ (Function.uncurry (W i)) (p,x) := by
    have h := (hF i).contDiffAt ((hU.prod (A.param (C.index i)).open_source).mem_nhds
      (show (p₀+p,x) ∈ U ×ˢ (A.param (C.index i)).source from ⟨hp0 p hp,hsub i hx⟩))
    exact h.comp (p,x) ((contDiffAt_const.add contDiffAt_fst).prodMk contDiffAt_snd)
  choose K hK hb using fun m (i : Fin C.count) =>
    compact_parameter_spatialJet_bound (isCompact_closedBall (C.center i) (C.radius i)) ρ (W i) m (hW i)
  let B (m : ℕ) := ∑ i, K m i
  refine ⟨B,fun m => Finset.sum_nonneg fun i _ => hK m i,?_⟩
  intro m p p' hp hp' i x hx
  have hloc (z : Point n) (hz : z ∈ closedBall p₀ ρ) : z-p₀ ∈ closedBall (0 : Point n) ρ := by
    simpa only [mem_closedBall, dist_eq_norm, sub_zero] using hz
  have he := hb m i (p-p₀) (hloc p hp) (p'-p₀) (hloc p' hp') x hx
  have hd : (p-p₀)-(p'-p₀) = p-p' := by abel
  have he₁ : p₀+(p-p₀) = p := by abel
  have he₂ : p₀+(p'-p₀) = p' := by abel
  have h₁ : ContDiffAt ℝ ∞ (fun z => F i (p,z)) x :=
    ((hF i).contDiffAt ((hU.prod (A.param (C.index i)).open_source).mem_nhds
      (show (p,x) ∈ U ×ˢ (A.param (C.index i)).source from ⟨hρU hp,hsub i hx⟩))).comp x
        (contDiffAt_const.prodMk contDiffAt_id)
  have h₂ : ContDiffAt ℝ ∞ (fun z => F i (p',z)) x :=
    ((hF i).contDiffAt ((hU.prod (A.param (C.index i)).open_source).mem_nhds
      (show (p',x) ∈ U ×ˢ (A.param (C.index i)).source from ⟨hρU hp',hsub i hx⟩))).comp x
        (contDiffAt_const.prodMk contDiffAt_id)
  rw [fun_iteratedFDeriv_sub_apply (h₁.of_le (by simp)) (h₂.of_le (by simp))]
  have hi : ‖iteratedFDeriv ℝ m (fun z => F i (p,z)) x - iteratedFDeriv ℝ m (fun z => F i (p',z)) x‖
      ≤ K m i * ‖p-p'‖ := by simpa only [W,he₁,he₂,hd] using he
  exact hi.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun z _ => hK m z) (Finset.mem_univ i)) (norm_nonneg _))

private theorem norm_multilinear_evaluation_le_one {j : ℕ} (e : Fin j → Point n)
    (he : ∀ i, ‖e i‖ ≤ 1) : ‖ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Point n) (Vec d) e‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro T
  refine (T.le_opNorm e).trans ?_
  have hprod : ∏ i : Fin j, ‖e i‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => norm_nonneg (e i)) (fun i _ => he i)
  simpa only [one_mul] using mul_le_of_le_one_right (norm_nonneg T) hprod

set_option maxHeartbeats 1300000 in
/-- The joint chart hypothesis gives a continuous realized Sobolev tensor at
every base derivative order, with the angular Sobolev order held fixed. -/
theorem AnnularChartCover.realizesContinuousPhysicalAngularJet_of_jointSmooth
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hU : IsOpen U)
    (hbase : ContDiffOn ℝ ∞ q U)
    (hnormal : ∀ p ∈ U, ∀ θ, q p θ ∈ sphericalNormalFiber Γ θ)
    (hjoint : ∀ i, ContDiffOn ℝ ∞ (fun z : Point n × Vec l => q z.1 (A.param i z.2))
      (U ×ˢ (A.param i).source)) (s j : ℕ) :
    (∀ p ∈ U, RealizesPhysicalAngularJet A hsphere s j q p (physicalAngularSobolevJet A hsphere s j q p)) ∧
      ContinuousOn (physicalAngularSobolevJet A hsphere s j q) U := by
  classical
  let V (p : Point n) (θ : Γ) := weightedAngularHeightJet q 0 j p θ
  choose u hu using fun (p : U) (e : Fin j → Point n) =>
    C.exists_weightedAngularHeightJet_section_of_jointSmooth hU hbase hnormal hjoint p.property j e
  let F (p : U) : (∀ _ : Fin j, Point n) →ₘₗ[ℝ] LinkSobolev A s :=
    { toFun := fun e => smoothLinkSobolev A hsphere s (u p e)
      map_update_add' := fun w i a b => by
        simpa only [one_smul] using
          smoothLinkSobolev_linear_combination A hsphere s
            (u p (Function.update w i a)) (u p (Function.update w i b))
            (u p (Function.update w i (a+b))) 1 1 (fun θ => by
              apply Subtype.ext
              simpa only [one_smul,Submodule.coe_add,congrFun (hu p _)] using
                (V p.val θ).map_update_add w i a b)
      map_update_smul' := fun w i a b => by
        simpa only [RingHom.id_apply,zero_smul,add_zero] using
          smoothLinkSobolev_linear_combination A hsphere s
            (u p (Function.update w i b)) (u p (Function.update w i b))
            (u p (Function.update w i (a • b))) a 0 (fun θ => by
              apply Subtype.ext
              simpa only [zero_smul,add_zero,Submodule.coe_smul,congrFun (hu p _)] using
                (V p.val θ).map_update_smul w i a b) }
  let T (p : U) : Point n [×j]→L[ℝ] LinkSobolev A s :=
    { F p with cont := (F p).continuous_of_finiteDimensional }
  have hT (p : U) : RealizesPhysicalAngularJet A hsphere s j q p.val (T p) :=
    fun e => ⟨u p e,congrFun (hu p e),rfl⟩
  let G := physicalAngularSobolevJet A hsphere s j q
  have hEq (p : U) : T p = G p.val := (hT p).eq_physicalAngularSobolevJet
  refine ⟨?_,?_⟩
  · intro p hp
    change RealizesPhysicalAngularJet A hsphere s j q p (G p)
    rw [← hEq ⟨p,hp⟩]
    exact hT ⟨p,hp⟩
  intro p₀ hp₀
  obtain ⟨ρ,hρ,hρU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hp₀)
  let W (i : Fin C.count) (z : Point n × Vec l) := V z.1 (A.param (C.index i) z.2)
  have hW (i : Fin C.count) : ContDiffOn ℝ ∞ (W i) (U ×ˢ (A.param (C.index i)).source) :=
    contDiffOn_weightedAngularHeightJet_chart hU (C.index i) (hjoint (C.index i)) j
  obtain ⟨B,hB,hDiff⟩ := chart_derivative_difference_bound C W hU hW hρU
  obtain ⟨D,hD,hbound⟩ := C.exists_smoothLinkSobolev_sub_le_of_chart_derivative_bounds hsphere B hB
  have hsub (i : Fin C.count) : closedBall (C.center i) (C.radius i) ⊆ (A.param (C.index i)).source :=
    (closedBall_subset_closedBall (by linarith only [(C.good i).1])).trans (C.good i).2
  have hnorm (p : Point n) (hp : p ∈ closedBall p₀ ρ) : ‖G p - G p₀‖ ≤ D s * ‖p-p₀‖ := by
    apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (hD _) (norm_nonneg _))
    refine multilinear_bound_of_unit_tuples (G p - G p₀).toMultilinearMap ?_
    intro e he
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Point n) (Vec d) e
    have hL : ‖L‖ ≤ 1 := norm_multilinear_evaluation_le_one e he
    have hAt (i : Fin C.count) (x : Vec l) (hx : x ∈ closedBall (C.center i) (C.radius i))
        (p' : Point n) (hp' : p' ∈ U) : ContDiffAt ℝ ∞ (fun z => W i (p',z)) x := by
      let g (z : Vec l) := (p',z)
      have hg : ContDiffAt ℝ ∞ g x := contDiffAt_const.prodMk contDiffAt_id
      have hgx : g x ∈ U ×ˢ (A.param (C.index i)).source := ⟨hp',hsub i hx⟩
      have hWt : ContDiffAt ℝ ∞ (W i) (g x) :=
        (hW i).contDiffAt ((hU.prod (A.param (C.index i)).open_source).mem_nhds hgx)
      have hc := ContDiffAt.comp (g := W i) (f := g) x hWt hg
      exact hc
    obtain ⟨u₀,u₁,hu₀,hu₁,hnorm⟩ := hbound (fun θ => V p₀ θ e) (fun θ => V p θ e)
      ‖p-p₀‖ (norm_nonneg _)
      (fun θ => by
        exact ⟨congrFun (hu ⟨p₀,hp₀⟩ e) θ ▸ ((u ⟨p₀,hp₀⟩ e).val θ).property,
          congrFun (hu ⟨p,hρU hp⟩ e) θ ▸ ((u ⟨p,hρU hp⟩ e).val θ).property⟩)
      (fun i x hx => ⟨L.contDiff.contDiffAt.comp x (hAt i x hx p₀ hp₀),
        L.contDiff.contDiffAt.comp x (hAt i x hx p (hρU hp))⟩)
      (by
        intro i x hx m
        let f (z : Vec l) := W i (p,z) - W i (p₀,z)
        have hf : ContDiffAt ℝ ∞ f x := (hAt i x hx p (hρU hp)).sub (hAt i x hx p₀ hp₀)
        have heq : (fun z => V p (A.param (C.index i) z) e - V p₀ (A.param (C.index i) z) e) = L ∘ f :=
          funext fun z => (L.map_sub (W i (p,z)) (W i (p₀,z))).symm
        rw [heq]
        exact (L.norm_iteratedFDeriv_comp_left hf (n := m) (by simp)).trans
          ((mul_le_of_le_one_left (norm_nonneg _) hL).trans
            (hDiff m hp (mem_closedBall_self hρ.le) i x hx)))
    have hu₀' : u₀ = u ⟨p₀,hp₀⟩ e := Subtype.ext (funext fun θ => Subtype.ext
      ((congrFun hu₀ θ).trans (congrFun (hu ⟨p₀,hp₀⟩ e) θ).symm))
    have hu₁' : u₁ = u ⟨p,hρU hp⟩ e := Subtype.ext (funext fun θ => Subtype.ext
      ((congrFun hu₁ θ).trans (congrFun (hu ⟨p,hρU hp⟩ e) θ).symm))
    change ‖G p e - G p₀ e‖ ≤ _
    rw [← hEq ⟨p,hρU hp⟩, ← hEq ⟨p₀,hp₀⟩]
    change ‖smoothLinkSobolev A hsphere s (u ⟨p,hρU hp⟩ e) -
      smoothLinkSobolev A hsphere s (u ⟨p₀,hp₀⟩ e)‖ ≤ _
    simpa only [hu₀',hu₁'] using hnorm s
  change Tendsto G (𝓝[U] p₀) (𝓝 (G p₀))
  refine (tendsto_iff_norm_sub_tendsto_zero (f := G) (a := 𝓝[U] p₀) (b := G p₀)).mpr ?_
  have hc : Continuous (fun p : Point n => D s * ‖p-p₀‖) :=
    continuous_const.mul (continuous_id.sub continuous_const).norm
  have hSmall : Tendsto (fun p => D s * ‖p-p₀‖) (𝓝[U] p₀) (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using
      (hc.tendsto p₀).mono_left (nhdsWithin_le_nhds : 𝓝[U] p₀ ≤ 𝓝 p₀)
  refine squeeze_zero' (Eventually.of_forall fun p => (G p - G p₀).opNorm_nonneg) ?_ hSmall
  have hBall : ∀ᶠ p in 𝓝[U] p₀, p ∈ closedBall p₀ ρ :=
    (nhdsWithin_le_nhds : 𝓝[U] p₀ ≤ 𝓝 p₀) (closedBall_mem_nhds _ hρ)
  exact hBall.mono hnorm

/-- A physical divided field with jointly smooth angular charts is smooth in
every fixed angular Sobolev space away from the zero radial coordinate. -/
theorem contDiffOn_physicalAngularSobolevSection_of_jointSmooth
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hU : IsOpen U) (hr : ∀ p ∈ U, p.1 ≠ 0)
    (hbase : ContDiffOn ℝ ∞ q U) (hnormal : ∀ p ∈ U, ∀ θ, q p θ ∈ sphericalNormalFiber Γ θ)
    (hjoint : ∀ i, ContDiffOn ℝ ∞ (fun z : Point n × Vec l => q z.1 (A.param i z.2))
      (U ×ˢ (A.param i).source)) (s : ℕ) :
    ContDiffOn ℝ ∞ (physicalAngularSobolevSection A hsphere s q) U := by
  have h (j : ℕ) := (annularChartCover A).realizesContinuousPhysicalAngularJet_of_jointSmooth hsphere
    hU hbase hnormal hjoint s j
  apply contDiffOn_infty.mpr
  intro m
  exact (contDiffOn_physicalAngularSobolevSection hU hr hbase
    (fun j _ => (h j).1) (fun j _ => (h j).2)).1

end Schauder.Analyticity
