import Schauder.Geometry.Sphere.Jets.HmSecondChartJetPairing
import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

namespace Schauder

open scoped BigOperators InnerProductSpace

noncomputable section

theorem LinkAtlas.hm_traced_secondJet_skew_eq_ambient
    (P : LinkAtlas 2 hmSphere) (c : Fin P.count)
    (u v : hmSphere → Vec 3) (p : Vec 2) (hp : p ∈ (P.param c).source)
    (huT : ∀ θ : hmSphere, ⟪u θ, θ.val⟫_ℝ = 0)
    (hvT : ∀ θ : hmSphere, ⟪v θ, θ.val⟫_ℝ = 0)
    (hu : ContDiffOn ℝ 2 (fun q => u ((P.param c) q)) (P.param c).source)
    (hv : ContDiffOn ℝ 2 (fun q => v ((P.param c) q)) (P.param c).source) :
    let x : Vec 2 → hmSphere := P.param c
    let gInv := (linkChartMetric x p)⁻¹
    let D := fun (w : hmSphere → Vec 3) (i j : Fin 2) =>
      chartPartial i (fun q => chartPartial j (fun r => w (x r)) q) p -
        ∑ b : Fin 2, linkChristoffel x p i j b • chartPartial b (fun q => w (x q)) p
    (∑ i : Fin 2, ∑ j : Fin 2, gInv i j *
      (⟪hmChartJet x u 2 p ![i, j], v (x p)⟫_ℝ -
        ⟪u (x p), hmChartJet x v 2 p ![i, j]⟫_ℝ)) =
    (∑ i : Fin 2, ∑ j : Fin 2, gInv i j *
      (⟪D u i j, v (x p)⟫_ℝ - ⟪u (x p), D v i j⟫_ℝ)) := by
  intro x gInv D
  have hmetric : (linkChartMetric x p).transpose = linkChartMetric x p := by
    ext i j
    change ⟪linkChartVector x j p, linkChartVector x i p⟫_ℝ =
      ⟪linkChartVector x i p, linkChartVector x j p⟫_ℝ
    exact real_inner_comm _ _
  have hinv : gInv.transpose = gInv := by
    change ((linkChartMetric x p)⁻¹).transpose = (linkChartMetric x p)⁻¹
    rw [Matrix.transpose_nonsing_inv, hmetric]
  have hsym (i j : Fin 2) : gInv i j = gInv j i :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M j i) hinv
  have hpair (w z : hmSphere → Vec 3)
      (hwT : ∀ θ : hmSphere, ⟪w θ, θ.val⟫_ℝ = 0)
      (hw : ContDiffOn ℝ 2 (fun q => w ((P.param c) q)) (P.param c).source)
      (hz : ⟪z (x p), (x p).val⟫_ℝ = 0) (i j : Fin 2) :
      ⟪hmChartJet x w 2 p ![i, j], z (x p)⟫_ℝ =
        ⟪D w i j, z (x p)⟫_ℝ +
          ⟪w (x p), linkChartVector x j p⟫_ℝ *
            ⟪linkChartVector x i p, z (x p)⟫_ℝ := by
    simpa only [D, inner_sub_left, sum_inner, real_inner_smul_left] using
      P.inner_hmChartJet_two_eq c p hp w hwT hw i j (z (x p)) hz
  let E (i j : Fin 2) :=
    gInv i j * (⟪u (x p), linkChartVector x j p⟫_ℝ *
      ⟪linkChartVector x i p, v (x p)⟫_ℝ)
  let F (i j : Fin 2) :=
    gInv i j * (⟪v (x p), linkChartVector x j p⟫_ℝ *
      ⟪linkChartVector x i p, u (x p)⟫_ℝ)
  have hskew (i j : Fin 2) :
      gInv i j * (⟪hmChartJet x u 2 p ![i, j], v (x p)⟫_ℝ -
        ⟪u (x p), hmChartJet x v 2 p ![i, j]⟫_ℝ) =
      gInv i j * (⟪D u i j, v (x p)⟫_ℝ - ⟪u (x p), D v i j⟫_ℝ) +
        (E i j - F i j) := by
    have hvpair :
        ⟪u (x p), hmChartJet x v 2 p ![i, j]⟫_ℝ =
          ⟪u (x p), D v i j⟫_ℝ +
            ⟪v (x p), linkChartVector x j p⟫_ℝ *
              ⟪linkChartVector x i p, u (x p)⟫_ℝ := by
      calc
        _ = ⟪hmChartJet x v 2 p ![i, j], u (x p)⟫_ℝ := real_inner_comm _ _
        _ = ⟪D v i j, u (x p)⟫_ℝ + _ := hpair v u hvT hv (huT (x p)) i j
        _ = _ := congrArg (fun a : ℝ => a + _) (show
          ⟪D v i j, u (x p)⟫_ℝ = ⟪u (x p), D v i j⟫_ℝ from real_inner_comm _ _)
    calc
      _ = _ := congrArg₂ (fun a b : ℝ => gInv i j * (a - b))
        (hpair u v huT hu (hvT (x p)) i j) hvpair
      _ = _ := by
        dsimp only [E, F]
        ring
  have hcancel : (∑ i : Fin 2, ∑ j : Fin 2, E i j) =
      ∑ i : Fin 2, ∑ j : Fin 2, F i j := by
    calc
      (∑ i : Fin 2, ∑ j : Fin 2, E i j) =
          ∑ i : Fin 2, ∑ j : Fin 2, E j i := Finset.sum_comm
      _ = ∑ i : Fin 2, ∑ j : Fin 2, F i j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hvj : ⟪linkChartVector x j p, v (x p)⟫_ℝ =
            ⟪v (x p), linkChartVector x j p⟫_ℝ := real_inner_comm _ _
        have hui : ⟪u (x p), linkChartVector x i p⟫_ℝ =
            ⟪linkChartVector x i p, u (x p)⟫_ℝ := real_inner_comm _ _
        calc
          E j i = gInv i j * (⟪linkChartVector x i p, u (x p)⟫_ℝ *
              ⟪v (x p), linkChartVector x j p⟫_ℝ) :=
            congrArg₂ (fun a b : ℝ => a * b) (hsym j i) (congrArg₂ (· * ·) hui hvj)
          _ = F i j := congrArg (fun a : ℝ => gInv i j * a) (mul_comm _ _)
  simp only [hskew, Finset.sum_add_distrib, Finset.sum_sub_distrib, hcancel,
    sub_self, add_zero]

end

end Schauder
