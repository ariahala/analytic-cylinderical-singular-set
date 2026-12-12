import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraphVariation
import Schauder.Geometry.Link.Jacobi.LinkTranslationChartGeometry

/-! The two-jet velocity of a normalized normal graph needs only two spatial derivatives. -/

namespace Schauder.Analyticity

open Asymptotics Filter Set
open scoped InnerProductSpace Topology

noncomputable section

variable {d l : ℕ} {Γ : Set (Vec d)}

-- Restricting the derivative of a joint map to the spatial variable loses one spatial derivative.
private theorem contDiffAt_spaceSlice_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × Vec l → F} {p : Vec l} (n : ℕ) (hf : ContDiffAt ℝ (n + 1 : ℕ) f (0, p)) :
    ContDiffAt ℝ n (fun z : ℝ × Vec l => fderiv ℝ (fun q => f (z.1, q)) z.2) (0, p) := by
  let restrict : ((ℝ × Vec l) →L[ℝ] F) →L[ℝ] (Vec l →L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ (Vec l) (ℝ × Vec l) F).flip
      (ContinuousLinearMap.inr ℝ ℝ (Vec l))
  have hD : ContDiffAt ℝ n (fderiv ℝ f) ((0 : ℝ), p) :=
    hf.fderiv_right (m := n) (by exact_mod_cast le_rfl)
  have h := restrict.contDiff.contDiffAt.comp ((0 : ℝ), p) hD
  apply h.congr_of_eventuallyEq
  filter_upwards [hf.eventually (by simp)] with z hz
  have hd : DifferentiableAt ℝ f z :=
    hz.differentiableAt (by exact_mod_cast Nat.succ_ne_zero n)
  exact (hd.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)).fderiv

private theorem contDiffAt_spaceSlice_partial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × Vec l → F} {p : Vec l} (n : ℕ) (hf : ContDiffAt ℝ (n + 1 : ℕ) f (0, p))
    (a : Fin l) :
    ContDiffAt ℝ n (fun z : ℝ × Vec l => chartPartial a (fun q => f (z.1, q)) z.2) (0, p) :=
  (contDiffAt_spaceSlice_fderiv n hf).clm_apply contDiffAt_const

private theorem hasDerivAt_sq_smul_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : ContinuousAt f 0) : HasDerivAt (fun t : ℝ => t ^ 2 • f t) 0 0 := by
  apply HasDerivAt.of_isLittleO
  simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_smul, smul_zero, sub_zero, smul_eq_mul, mul_one]
    using (isLittleO_pow_id (𝕜 := ℝ) one_lt_two).smul_isBigO
      (isBigO_const_of_tendsto hf (one_ne_zero : (1 : ℝ) ≠ 0))

private theorem hasDerivAt_quadRemainder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R : ℝ → F} (hR : ContinuousAt R 0) (x u : F) :
    HasDerivAt (fun t : ℝ => x + t • u + t ^ 2 • R t) u 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x).add (hasDerivAt_sq_smul_zero hR)
  change HasDerivAt ((fun t : ℝ => x + t • u) + fun t => t ^ 2 • R t) u 0
  simpa only [id_eq, one_smul, add_zero] using h

set_option maxHeartbeats 600000 in
private theorem exists_linkNormalGraphChart_quadRemainder (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : NormalSection Γ)
    (i : Fin A.count) (p : (A.param i).source)
    (hU : ContDiffAt ℝ 2 (fun q => (u (A.param i q)).val) p.val) :
    ∃ R : ℝ × Vec l → Vec d, ContDiffAt ℝ 2 R (0, p.val) ∧
      ∀ t q, (linkNormalGraphChart A (t • u) i q).val =
        (A.param i q).val + t • (u (A.param i q)).val + t ^ 2 • R (t, q) := by
  let x (q : Vec l) := (A.param i q).val
  let U (q : Vec l) := (u (A.param i q)).val
  let Y (z : ℝ × Vec l) := x z.2 + z.1 • U z.2
  let w (z : ℝ × Vec l) := ‖U z.2‖ ^ 2
  let s (z : ℝ × Vec l) := 1 + z.1 ^ 2 * w z
  let r (z : ℝ × Vec l) := Real.sqrt (s z)
  let R (z : ℝ × Vec l) := -(w z / (r z * (r z + 1))) • Y z
  have hs (z) : 0 < s z := by dsimp only [s, w]; positivity
  have hr (z) : 0 < r z := Real.sqrt_pos.2 (hs z)
  have hNear : ContDiffAt ℝ 2 R (0, p.val) := by
    have hx : ContDiffAt ℝ 2 x p.val :=
      (A.smooth_param i 2).contDiffAt ((A.param i).open_source.mem_nhds p.property)
    have hX : ContDiffAt ℝ 2 (fun z : ℝ × Vec l => x z.2) (0, p.val) :=
      hx.snd' (f := x)
    have hV : ContDiffAt ℝ 2 (fun z : ℝ × Vec l => U z.2) (0, p.val) :=
      hU.snd' (f := U)
    have ht : ContDiffAt ℝ 2 (Prod.fst : ℝ × Vec l → ℝ) (0, p.val) := contDiffAt_fst
    have hw : ContDiffAt ℝ 2 w (0, p.val) := by
      simpa only [w, real_inner_self_eq_norm_sq] using hV.inner ℝ hV
    have hS : ContDiffAt ℝ 2 s (0, p.val) :=
      contDiffAt_const.add ((ht.pow 2).mul hw)
    have hR : ContDiffAt ℝ 2 r (0, p.val) :=
      (Real.contDiffAt_sqrt (hs (0, p.val)).ne').comp (0, p.val) hS
    have hd : r (0, p.val) * (r (0, p.val) + 1) ≠ 0 := by
      have := hr (0, p.val)
      positivity
    exact ((hw.div (hR.mul (hR.add contDiffAt_const)) hd).neg).smul (hX.add (ht.smul hV))
  refine ⟨R, hNear, fun t q => ?_⟩
  have hOrth : ⟪x q, U q⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (mem_insert (x q) (linkVelocities Γ (A.param i q))))
      (u (A.param i q)).property
  have hSq : ‖Y (t, q)‖ ^ 2 = s (t, q) := by
    change ‖x q + t • U q‖ ^ 2 = 1 + t ^ 2 * ‖U q‖ ^ 2
    rw [norm_add_sq_real, real_inner_smul_right, hOrth, hsphere (A.param i q), norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have heq : ‖Y (t, q)‖ = r (t, q) := by
    change _ = Real.sqrt (s (t, q))
    rw [← hSq, Real.sqrt_sq (norm_nonneg _)]
  have hInv : (r (t, q))⁻¹ = 1 + t ^ 2 * -(w (t, q) / (r (t, q) * (r (t, q) + 1))) := by
    have hr' := hr (t, q)
    have hr1 : r (t, q) + 1 ≠ 0 := by positivity
    have hProd := Real.sq_sqrt (hs (t, q)).le
    change r (t, q) ^ 2 = 1 + t ^ 2 * w (t, q) at hProd
    field_simp [hr'.ne', hr1]
    nlinarith only [hProd]
  change ‖Y (t, q)‖⁻¹ • Y (t, q) = Y (t, q) + t ^ 2 • R (t, q)
  rw [heq, hInv, add_smul, one_smul]
  congr 1
  exact (smul_smul _ _ _).symm

private theorem tendsTo_timeAxis (p : Vec l) :
    Tendsto (fun t : ℝ => (t, p)) (𝓝 0) (𝓝 (0, p)) :=
  (continuous_id.prodMk continuous_const).continuousAt

private theorem eventually_contDiffAt_spaceSlice {R : ℝ × Vec l → Vec d} {p : Vec l}
    (n : ℕ) (hR : ContDiffAt ℝ n R (0, p)) :
    ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ n (fun q => R (t, q)) p := by
  filter_upwards [(tendsTo_timeAxis p).eventually (hR.eventually (by simp))] with t hRt
  have ht : ContDiffAt ℝ n (fun q : Vec l => (t, q)) p :=
    contDiffAt_const.prodMk contDiffAt_id
  exact ContDiffAt.comp (g := R) (f := fun q : Vec l => (t, q)) p hRt ht

private theorem fderiv_add_sq_smul {f g h : Vec l → Vec d} {p : Vec l}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p)
    (hh : DifferentiableAt ℝ h p) (t : ℝ) :
    fderiv ℝ (fun q => f q + t • g q + t ^ 2 • h q) p =
      fderiv ℝ f p + t • fderiv ℝ g p + t ^ 2 • fderiv ℝ h p := by
  have hD := (hf.hasFDerivAt.add (hg.hasFDerivAt.const_smul t)).add
    (hh.hasFDerivAt.const_smul (t ^ 2))
  exact hD.fderiv

set_option maxHeartbeats 600000 in
private theorem hasDerivAt_spaceSlice_fderiv_of_quadRemainder
    {x U : Vec l → Vec d} {X : ℝ → Vec l → Vec d} {R : ℝ × Vec l → Vec d} {p : Vec l}
    (hx : ContDiffAt ℝ 1 x p) (hU : ContDiffAt ℝ 1 U p) (hR : ContDiffAt ℝ 1 R (0, p))
    (hX : ∀ᶠ t in 𝓝 0, X t =ᶠ[𝓝 p] fun q => x q + t • U q + t ^ 2 • R (t, q)) :
    HasDerivAt (fun t => fderiv ℝ (X t) p) (fderiv ℝ U p) 0 := by
  have hCont : ContinuousAt (fun t : ℝ => fderiv ℝ (fun q => R (t, q)) p) 0 :=
    (contDiffAt_spaceSlice_fderiv 0 hR).continuousAt.tendsto.comp (tendsTo_timeAxis p)
  apply (hasDerivAt_quadRemainder hCont (fderiv ℝ x p) (fderiv ℝ U p)).congr_of_eventuallyEq
  filter_upwards [hX, eventually_contDiffAt_spaceSlice 1 hR] with t ht hRt
  exact ht.fderiv_eq.trans
    (fderiv_add_sq_smul (hx.differentiableAt (by simp)) (hU.differentiableAt (by simp))
      (hRt.differentiableAt (by simp)) t)

set_option maxHeartbeats 800000 in
private theorem hasDerivAt_spaceSlice_chartHessian_of_quadRemainder
    {x U : Vec l → Vec d} {X : ℝ → Vec l → Vec d} {R : ℝ × Vec l → Vec d} {p : Vec l}
    (hx : ContDiffAt ℝ 2 x p) (hU : ContDiffAt ℝ 2 U p) (hR : ContDiffAt ℝ 2 R (0, p))
    (hX : ∀ t q, X t q = x q + t • U q + t ^ 2 • R (t, q)) (a b : Fin l) :
    HasDerivAt (fun t => chartPartial a (chartPartial b (X t)) p)
      (chartPartial a (chartPartial b U) p) 0 := by
  let Rb (z : ℝ × Vec l) := chartPartial b (fun q => R (z.1, q)) z.2
  have hRb : ContDiffAt ℝ 1 Rb (0, p) := contDiffAt_spaceSlice_partial 1 hR b
  have hPartial {f : Vec l → Vec d} (hf : ContDiffAt ℝ 2 f p) :
      ContDiffAt ℝ 1 (chartPartial b f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hXb : ∀ᶠ t in 𝓝 0, chartPartial b (X t) =ᶠ[𝓝 p]
      fun q => chartPartial b x q + t • chartPartial b U q + t ^ 2 • Rb (t, q) := by
    filter_upwards [eventually_contDiffAt_spaceSlice 2 hR] with t hRt
    filter_upwards [hx.eventually (by simp), hU.eventually (by simp), hRt.eventually (by simp)]
      with q hxq hUq hRq
    have hD : fderiv ℝ (X t) q =
        fderiv ℝ x q + t • fderiv ℝ U q + t ^ 2 • fderiv ℝ (fun y => R (t, y)) q :=
      (congrArg (fun f => fderiv ℝ f q) (funext (hX t))).trans
        (fderiv_add_sq_smul (hxq.differentiableAt (by norm_num)) (hUq.differentiableAt (by norm_num))
          (hRq.differentiableAt (by norm_num)) t)
    exact congrArg (fun L : Vec l →L[ℝ] Vec d => L (EuclideanSpace.single b 1)) hD
  have hD := hasDerivAt_spaceSlice_fderiv_of_quadRemainder
    (x := chartPartial b x) (U := chartPartial b U) (X := fun t => chartPartial b (X t)) (R := Rb)
    (hPartial hx) (hPartial hU) hRb hXb
  let eval : (Vec l →L[ℝ] Vec d) →L[ℝ] Vec d :=
    ContinuousLinearMap.apply ℝ (Vec d) (EuclideanSpace.single a (1 : ℝ))
  exact eval.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hD

/-- The first and second spatial jets of a normalized normal graph have
time velocities given by the corresponding ambient jets of the height. -/
theorem hasDerivAt_linkNormalGraphChart_spatialJets_of_contDiffAt (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : NormalSection Γ)
    (i : Fin A.count) (p : (A.param i).source)
    (hU : ContDiffAt ℝ 2 (fun q => (u (A.param i q)).val) p.val) :
    let U (q : Vec l) := (u (A.param i q)).val
    let X (t : ℝ) (q : Vec l) := (linkNormalGraphChart A (t • u) i q).val
    HasDerivAt (fun t => fderiv ℝ (X t) p.val) (fderiv ℝ U p.val) 0 ∧
    ∀ a b, HasDerivAt (fun t => chartPartial a (chartPartial b (X t)) p.val)
      (chartPartial a (chartPartial b U) p.val) 0 := by
  intro U X
  obtain ⟨R, hR, hX⟩ := exists_linkNormalGraphChart_quadRemainder A hsphere u i p hU
  have hx : ContDiffAt ℝ 2 (fun q => (A.param i q).val) p.val :=
    (A.smooth_param i 2).contDiffAt ((A.param i).open_source.mem_nhds p.property)
  refine ⟨?_, fun a b => hasDerivAt_spaceSlice_chartHessian_of_quadRemainder
    (X := X) (U := U) hx hU hR hX a b⟩
  have hNear : ∀ᶠ t in 𝓝 0, X t =ᶠ[𝓝 p.val]
      fun q => (A.param i q).val + t • U q + t ^ 2 • R (t, q) :=
    Eventually.of_forall fun t => Eventually.of_forall (hX t)
  exact hasDerivAt_spaceSlice_fderiv_of_quadRemainder (X := X) (U := U)
    (hx.of_le (by norm_num)) (hU.of_le (by norm_num)) (hR.of_le (by norm_num)) hNear

end

end Schauder.Analyticity
