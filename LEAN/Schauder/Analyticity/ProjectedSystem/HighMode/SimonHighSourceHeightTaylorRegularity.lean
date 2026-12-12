import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighEulerTrialCoefficients
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceChart
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonCovariantAreaUniformTaylor
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! # Angular smoothness of the covariant high Taylor covector -/

namespace Schauder.Analyticity

open Filter Set
open scoped ContDiff Topology

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

local notation "𝒥" => SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l

set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 1800
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

open private contDiffAt_rightSliceDerivative contDiffAt_simonPhysicalFieldJet_of_smooth
  from Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighEulerTrialCoefficients
open private contDiffAt_smul_normed from Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiFluxRegularity

private theorem contDiffAt_heightChartShear (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source) (z : 𝒥) :
    ContDiffAt ℝ ∞ (fun w : Vec l × 𝒥 =>
      simonTranslationChartShear A i w.1 w.2) (x,z) ∧
    ContDiffAt ℝ ∞ (fun w : Vec l × 𝒥 =>
      (simonTranslationChartShear A i w.1).symm w.2) (x,z) := by
  let N (x : Vec l) := (sphericalNormalFiber Γ (A.param i x)).starProjection
  let p : Vec l × 𝒥 := (x,z)
  let C (w : Vec l × 𝒥) := (fderiv ℝ N w.1).flip (w.2.2.2.2.1)
  have hN : ContDiffAt ℝ ∞ N x := contDiffAt_infty.mpr (fun m => A.contDiffAt_sphericalNormalProjection hs hx m)
  have hDN : ContDiffAt ℝ ∞ (fun w : Vec l × 𝒥 => fderiv ℝ N w.1) p :=
    (hN.fderiv_right (m := ∞) (by simp)).comp p contDiffAt_fst
  let e (a : Fin l) := EuclideanSpace.single a (1 : ℝ)
  let L (a : Fin l) : Vec d →L[ℝ] (Vec l →L[ℝ] Vec d) :=
    ContinuousLinearMap.smulRightL ℝ (Vec l) (Vec d) (EuclideanSpace.proj a)
  let v (w : Vec l × 𝒥) := w.2.2.2.2.1
  have hv : ContDiffAt ℝ ∞ v p := by fun_prop
  have hCol (a : Fin l) :
      ContDiffAt ℝ ∞ (fun w : Vec l × 𝒥 => fderiv ℝ N w.1 (e a) (v w)) p :=
    (hDN.clm_apply contDiffAt_const).clm_apply hv
  have hC : ContDiffAt ℝ ∞ C p := by
    have hEq : C = fun w => ∑ a, L a (fderiv ℝ N w.1 (e a) (v w)) := by
      funext w
      ext y : 1
      have hy : (∑ a, y a • e a) = y := by
        simpa only [e, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
          (EuclideanSpace.basisFun (Fin l) ℝ).sum_repr y
      change fderiv ℝ N w.1 y (v w) = _
      conv_lhs => rw [← hy]
      simp only [map_sum, map_smul, sum_apply, smul_apply]
      rfl
    rw [hEq]
    exact ContDiffAt.sum fun a _ => (L a).contDiff.contDiffAt.comp p (hCol a)
  have hAng : ContDiffAt ℝ ∞ (fun w : Vec l × 𝒥 => w.2.2.2.2.2.2) p := by fun_prop
  have h₀ : ContDiffAt ℝ ∞ (fun w : Vec l × 𝒥 => w.2.1) p := by fun_prop
  have h₁ : ContDiffAt ℝ ∞ (fun w : Vec l × 𝒥 => w.2.2.1) p := by fun_prop
  have h₂ : ContDiffAt ℝ ∞ (fun w : Vec l × 𝒥 => w.2.2.2.1) p := by fun_prop
  have h₃ : ContDiffAt ℝ ∞ (fun w : Vec l × 𝒥 => w.2.2.2.2.1) p := by fun_prop
  have h₄ : ContDiffAt ℝ ∞ (fun w : Vec l × 𝒥 => w.2.2.2.2.2.1) p := by fun_prop
  exact ⟨h₀.prodMk (h₁.prodMk (h₂.prodMk (h₃.prodMk (h₄.prodMk (hC.add hAng))))),
    h₀.prodMk (h₁.prodMk (h₂.prodMk (h₃.prodMk (h₄.prodMk (hAng.sub hC)))))⟩

private theorem contDiffAt_linearizedJetOnZero {X E F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {J : X → E → F} {z : X → E} {x : X}
    (hJD : ContDiffAt ℝ ∞ (fun y : X × E => J y.1 y.2) (x, 0))
    (hZ : ContDiffAt ℝ ∞ z x) :
    ContDiffAt ℝ ∞ (fun y => fderiv ℝ (J y) 0 (z y)) x := by
  let W (y : X × ℝ) : X × E := (y.1, y.2 • z y.1)
  let ray (y : X × ℝ) : F := J y.1 (y.2 • z y.1)
  have hZfst : ContDiffAt ℝ ∞ (fun y : X × ℝ => z y.1) (x, (0 : ℝ)) :=
    hZ.fun_comp (x, (0 : ℝ)) (f := Prod.fst) contDiffAt_fst
  have hW : ContDiffAt ℝ ∞ W (x, (0 : ℝ)) :=
    contDiffAt_fst.prodMk (contDiffAt_smul_normed contDiffAt_snd hZfst)
  have hF : ContDiffAt ℝ ∞ ray (x, (0 : ℝ)) := by
    change ContDiffAt ℝ ∞ ((fun y : X × E => J y.1 y.2) ∘ W) (x, (0 : ℝ))
    have hW0 : W (x, (0 : ℝ)) = (x, (0 : E)) :=
      congrArg (fun w : E => (x,w)) (zero_smul ℝ (z x))
    exact (hW0.symm ▸ hJD).comp _ hW
  have hDJ : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (fun t : ℝ => ray (y,t)) 0 1) x :=
    (contDiffAt_rightSliceDerivative (f := ray) (g := fun y : X => (y,(0 : ℝ)))
      hF (contDiffAt_id.prodMk contDiffAt_const)).clm_apply contDiffAt_const
  have hTendsto : Tendsto (fun y : X => (y,(0 : E))) (𝓝 x) (𝓝 (x,(0 : E))) :=
    (continuous_id.prodMk continuous_const).tendsto x
  have hNearPair : ∀ᶠ w : X × E in 𝓝 (x,(0 : E)),
      ContDiffAt ℝ 1 (fun z : X × E => J z.1 z.2) w :=
    (hJD.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  have hNear : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 (fun z : X × E => J z.1 z.2) (y,0) :=
    hTendsto.eventually hNearPair
  apply hDJ.congr_of_eventuallyEq
  filter_upwards [hNear] with y hy
  have hy' : DifferentiableAt ℝ (J y) 0 :=
    ((hy.comp (0 : E) (f := fun w => (y,w)) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      one_ne_zero)
  have hEq : lineDeriv ℝ (J y) (0 : E) (z y) = fderiv ℝ (J y) 0 (z y) :=
    hy'.lineDeriv_eq_fderiv
  simpa only [lineDeriv, zero_add, ray, deriv] using hEq.symm

/-- The area covector Taylor remainder, evaluated on the smooth actual trial
jet, is smooth in the chart coordinate on the regular part of a trial. -/
theorem HasSimonGaugeModelGeometry.contDiffAt_highHeightTaylorCovector
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hk : k = l + 1) (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ, Vec d)) (p : Point n) (hp : 0 < p.1) (hbU : b p ∈ U)
    (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p)
    (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source)
    (hH : ContDiffAt ℝ ∞ (fun z : Point n × Vec l => H z.1 (A.param i z.2)) (p,x))
    (hReg : 0 < simonAreaFirstJetDensity A v hk i x (simonPhysicalFieldJet A a b H p i x)) :
    let J (x : Vec l) := fderiv ℝ (simonCovariantAreaFirstJetDensity (n := n) A v hk i x)
    let z (x : Vec l) := simonTranslationCovariantTrialJet A a b H p i x
    ContDiffAt ℝ ∞ (fun x => J x (z x) - J x 0 - fderiv ℝ (J x) 0 (z x)) x := by
  intro J z
  let G (x : Vec l) := simonPhysicalFieldJet A a b H p i x
  let T (x : Vec l) := simonTranslationChartShear (E := ↥(linkDegreeOneSubspace A k)) (n := n) A i x
  let raw (w : Vec l × 𝒥) := simonAreaFirstJetDensity A v hk i w.1 w.2
  let cov (w : Vec l × 𝒥) := simonCovariantAreaFirstJetDensity A v hk i w.1 w.2
  let P (w : Vec l × 𝒥) := (w.1,T w.1 w.2)
  have hG : ContDiffAt ℝ ∞ G x :=
    (contDiffAt_simonPhysicalFieldJet_of_smooth a b H p i x hp ha hb hH).comp x
      (contDiffAt_const.prodMk contDiffAt_id)
  have hZ : ContDiffAt ℝ ∞ z x := by
    change ContDiffAt ℝ ∞
      ((fun w : Vec l × 𝒥 => (simonTranslationChartShear A i w.1).symm w.2) ∘
        (fun y => (y,G y))) x
    exact (contDiffAt_heightChartShear (k := k) (n := n) hs i hx (G x)).2.comp x
      (contDiffAt_id.prodMk hG)
  have hPa : ContDiffAt ℝ ∞ P (x,z x) := contDiffAt_fst.prodMk
    (contDiffAt_heightChartShear (k := k) (n := n) hs i hx (z x)).1
  have hz : P (x,z x) = (x,G x) := Prod.ext rfl ((T x).apply_symm_apply _)
  have hRaw : ContDiffAt ℝ ∞ raw (x,G x) := hg.contDiffAt_simonAreaFirstJetDensity_chart_of_pos hU hk i hx _ hbU hReg
  have hCov : ContDiffAt ℝ ∞ cov (x,z x) := by
    change ContDiffAt ℝ ∞ (raw ∘ P) (x,z x)
    exact (hz.symm ▸ hRaw).comp _ hPa
  have hJo : ContDiffAt ℝ ∞ (fun x => J x (z x)) x :=
    contDiffAt_rightSliceDerivative (f := cov) (g := fun y : Vec l => (y,z y)) hCov
      (contDiffAt_id.prodMk hZ)
  obtain ⟨_,_,_,_,hDir,hTr,_⟩ := hg
  have hZero : ContDiffAt ℝ ∞ cov (x,0) := contDiffAt_simonCovariantAreaFirstJetDensity (n := n)
    hs hU h₀ v hv hk i (hDir i) (hTr i) hx
  have hJD : ContDiffAt ℝ ∞ (fun y : Vec l × 𝒥 => J y.1 y.2) (x,0) :=
    contDiffAt_rightSliceDerivative (f := cov) (g := id) hZero contDiffAt_id
  have hJ0 : ContDiffAt ℝ ∞ (fun x => J x 0) x :=
    hJD.comp x (f := fun y : Vec l => (y,(0 : 𝒥))) (contDiffAt_id.prodMk contDiffAt_const)
  have hLin := contDiffAt_linearizedJetOnZero hJD hZ
  exact (hJo.sub hJ0).sub hLin

end
end Schauder.Analyticity
