import Schauder.Geometry.Sphere.Spectral.HmAmbientGradientModeSmoothCore
import Schauder.Geometry.Link.Jets.LinkChartJetSmooth

namespace Schauder

open scoped BigOperators ContDiff InnerProductSpace Manifold

noncomputable section

theorem LinkAtlas.contDiffOn_hmChartJet
    (P : LinkAtlas 2 hmSphere) (u : hmSphere → Vec 3)
    (hu : ∀ (i : Fin P.count) (m : ℕ),
      ContDiffOn ℝ m (fun p => u ((P.param i) p)) (P.param i).source)
    (i : Fin P.count) (j m : ℕ) (I : Fin j → Fin 2) :
    ContDiffOn ℝ m (fun p => hmChartJet (P.param i) u j p I)
      (P.param i).source := by
  induction j generalizing m with
  | zero =>
    exact hu i m
  | succ j ih =>
    intro p hp
    apply ContDiffAt.contDiffWithinAt
    letI := P.chartedSpace
    letI := P.isManifold
    let x := P.param i
    let X (q : Vec 2) : Vec 3 := (x q).val
    let J : Fin j → Fin 2 := fun b => I b.succ
    let W (K : Fin j → Fin 2) (q : Vec 2) : Vec 3 := hmChartJet x u j q K
    have hnear := x.open_source.mem_nhds hp
    have hw (K : Fin j → Fin 2) (a : ℕ) : ContDiffAt ℝ a (W K) p :=
      (ih a K).contDiffAt hnear
    have hD : ContDiffAt ℝ m (fderiv ℝ (W J)) p :=
      (hw J (m + 1)).fderiv_right (by exact_mod_cast le_rfl)
    have hpartial : ContDiffAt ℝ m (chartPartial (I 0) (W J)) p :=
      hD.clm_apply contDiffAt_const
    have hX : ContDiffAt ℝ m X p := by
      have hXM : ContMDiffAt (𝓘(ℝ, Vec 2)) (𝓘(ℝ, Vec 3)) ∞ X p :=
        (P.contMDiff_subtype_val (x p)).comp p (P.contMDiffAt_param hp)
      exact contDiffAt_infty.mp (contMDiffAt_iff_contDiffAt.mp hXM) m
    have hproj : ContDiffAt ℝ m
        (fun q => hmTangentProjection (x q) (chartPartial (I 0) (W J) q)) p := by
      change ContDiffAt ℝ m (fun q =>
        chartPartial (I 0) (W J) q -
          ⟪chartPartial (I 0) (W J) q, X q⟫_ℝ • X q) p
      have hinner : ContDiffAt ℝ m
          (fun q => ⟪chartPartial (I 0) (W J) q, X q⟫_ℝ) p := by
        apply ContDiffAt.inner
        · exact hpartial
        · exact hX
      exact hpartial.sub (hinner.smul hX)
    change ContDiffAt ℝ m (fun q =>
      hmTangentProjection (x q) (chartPartial (I 0) (W J) q) -
        ∑ b : Fin j, ∑ c : Fin 2,
          linkChristoffel x q (I 0) (J b) c • W (Function.update J b c) q) p
    apply hproj.sub
    apply ContDiffAt.sum
    intro b _
    apply ContDiffAt.sum
    intro c _
    exact ((P.contDiffOn_linkChristoffel i (I 0) (J b) c m).contDiffAt hnear).smul
      (hw (Function.update J b c) m)

end

end Schauder
