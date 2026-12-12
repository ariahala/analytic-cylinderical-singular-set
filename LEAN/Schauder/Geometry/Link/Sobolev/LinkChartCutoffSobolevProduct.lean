import Schauder.Geometry.Link.Sobolev.LinkChartCutoffSobolevUpper
import TauCeti.Analysis.Sobolev.BesselPotential.Algebra
import TauCeti.Analysis.Sobolev.BesselPotential.Postcomp

/-! # Products of localized scalar components of link sections -/

namespace Schauder

open MeasureTheory Set
open scoped BesselPotentialSpace ENNReal SchwartzMap

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- A pointwise product of two Schwartz scalar functions realizes the
product of their classes in the Euclidean Sobolev algebra. -/
theorem toBesselPotentialSpaceCLM_smulLeftCLM_eq_mulCLM
    {s : ℝ} (hs : (Module.finrank ℝ (Vec l) : ℝ) < 2 * s)
    (f g : 𝓢(Vec l, ℂ)) :
    let z := SchwartzMap.smulLeftCLM ℂ (f : Vec l → ℂ) g
    SchwartzMap.toBesselPotentialSpaceCLM s 2 z = BesselPotentialSpace.mulCLM hs
      (SchwartzMap.toBesselPotentialSpaceCLM s 2 f) (SchwartzMap.toBesselPotentialSpaceCLM s 2 g) := by
  intro z
  have hs₀ : 0 ≤ s := by linarith only [hs, (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ (Vec l)))]
  apply BesselPotentialSpace.inclusionLp_injective hs₀
  apply Lp.ext
  have h := BesselPotentialSpace.coeFn_toLp_inclusion_mulCLM hs hs₀
    (SchwartzMap.toBesselPotentialSpaceCLM s 2 f) (SchwartzMap.toBesselPotentialSpaceCLM s 2 g)
  simp only [BesselPotentialSpace.toLp_inclusion, BesselPotentialSpace.inclusionLp_toBesselPotentialSpaceCLM] at h
  rw [BesselPotentialSpace.inclusionLp_toBesselPotentialSpaceCLM]
  filter_upwards [h, f.coeFn_toLp 2, g.coeFn_toLp 2, z.coeFn_toLp 2] with p hp hf hg hz
  rw [hp, hf, hg, hz]
  exact SchwartzMap.smulLeftCLM_apply_apply f.hasTemperateGrowth _ _

/-- Above the Euclidean Sobolev algebra threshold, the product of two
localized scalar components is controlled by the weighted covariant jet
norms of the underlying smooth normal sections. The product in the
Sobolev space agrees with multiplication of the chart representatives. -/
theorem LinkAtlas.exists_norm_sobolev_chart_cutoff_component_product_le
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) (s : ℕ)
    (hs : (Module.finrank ℝ (Vec l) : ℝ) < 2 * (s : ℝ))
    {K : Set (Vec l)} (hK : IsCompact K) (hKi : K ⊆ (A.param i).source)
    (χ : 𝓢(Vec l, ℂ)) (hχ : tsupport χ ⊆ K) (L₁ L₂ : ComplexVec d →L[ℂ] ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u₁ u₂ : SmoothNormalSection A) (v₁ v₂ : LinkJetL2 A s),
      (∀ j : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec l)),
        (v₁ j) p = weightedJetComponent A u₁ j p) →
      (∀ j : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec l)),
        (v₂ j) p = weightedJetComponent A u₂ j p) →
      ∀ z₁ z₂ : 𝓢(Vec l, ComplexVec d),
        (∀ p, z₁ p = χ p • euclideanOfReal (u₁.val (A.param i p)).val) →
        (∀ p, z₂ p = χ p • euclideanOfReal (u₂.val (A.param i p)).val) →
        let w₁ := SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2 (z₁.postcompCLM L₁)
        let w₂ := SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2 (z₂.postcompCLM L₂)
        let w := BesselPotentialSpace.mulCLM hs w₁ w₂
        ‖w‖ ≤ C * ‖v₁‖ * ‖v₂‖ ∧
          (fun p => BesselPotentialSpace.inclusionLp (Nat.cast_nonneg s) w p) =ᵐ[volume]
            fun p => L₁ (z₁ p) * L₂ (z₂ p) := by
  obtain ⟨D, hD, hLocal⟩ :=
    A.exists_norm_sobolev_normalSection_chart_cutoff_le hsphere i s hK hKi χ hχ
  let P₁ := BesselPotentialSpace.postcomp (Vec l) (s : ℝ) 2 L₁
  let P₂ := BesselPotentialSpace.postcomp (Vec l) (s : ℝ) 2 L₂
  let mulH := BesselPotentialSpace.mulCLM hs
  let C := (‖mulH‖ * (‖P₁‖ * D)) * (‖P₂‖ * D)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg mulH.opNorm_nonneg (mul_nonneg P₁.opNorm_nonneg hD))
    (mul_nonneg P₂.opNorm_nonneg hD)
  refine ⟨C,hC,?_⟩
  intro u₁ u₂ v₁ v₂ hv₁ hv₂ z₁ z₂ hz₁ hz₂ w₁ w₂ w
  have h₁ : ‖w₁‖ ≤ (‖P₁‖ * D) * ‖v₁‖ := by
    dsimp only [w₁]
    rw [SchwartzMap.toBesselPotentialSpaceCLM_postcompCLM]
    calc
      _ ≤ ‖P₁‖ * ‖SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2 z₁‖ := P₁.le_opNorm _
      _ ≤ ‖P₁‖ * (D * ‖v₁‖) := mul_le_mul_of_nonneg_left (hLocal u₁ v₁ hv₁ z₁ hz₁) P₁.opNorm_nonneg
      _ = _ := (mul_assoc _ _ _).symm
  have h₂ : ‖w₂‖ ≤ (‖P₂‖ * D) * ‖v₂‖ := by
    dsimp only [w₂]
    rw [SchwartzMap.toBesselPotentialSpaceCLM_postcompCLM]
    calc
      _ ≤ ‖P₂‖ * ‖SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2 z₂‖ := P₂.le_opNorm _
      _ ≤ ‖P₂‖ * (D * ‖v₂‖) := mul_le_mul_of_nonneg_left (hLocal u₂ v₂ hv₂ z₂ hz₂) P₂.opNorm_nonneg
      _ = _ := (mul_assoc _ _ _).symm
  constructor
  · calc
      ‖w‖ ≤ ‖mulH w₁‖ * ‖w₂‖ := (mulH w₁).le_opNorm _
      _ ≤ (‖mulH‖ * ‖w₁‖) * ‖w₂‖ :=
        mul_le_mul_of_nonneg_right (mulH.le_opNorm _) (norm_nonneg _)
      _ ≤ (‖mulH‖ * ((‖P₁‖ * D) * ‖v₁‖)) * ((‖P₂‖ * D) * ‖v₂‖) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h₁ mulH.opNorm_nonneg) h₂ (norm_nonneg _)
        exact mul_nonneg mulH.opNorm_nonneg (mul_nonneg (mul_nonneg P₁.opNorm_nonneg hD) (norm_nonneg _))
      _ = _ := by dsimp only [C]; ring
  · have hs₀ : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have hProduct := BesselPotentialSpace.coeFn_toLp_inclusion_mulCLM hs hs₀ w₁ w₂
    have hIncl₁ := BesselPotentialSpace.inclusionLp_toBesselPotentialSpaceCLM (p := 2) hs₀ (z₁.postcompCLM L₁)
    have hIncl₂ := BesselPotentialSpace.inclusionLp_toBesselPotentialSpaceCLM (p := 2) hs₀ (z₂.postcompCLM L₂)
    have hSch₁ := (z₁.postcompCLM L₁).coeFn_toLp 2
    have hSch₂ := (z₂.postcompCLM L₂).coeFn_toLp 2
    simp only [BesselPotentialSpace.toLp_inclusion] at hProduct
    change (fun p => BesselPotentialSpace.inclusionLp hs₀ w p) =ᵐ[volume] _
    filter_upwards [hProduct,hSch₁,hSch₂] with p hp hp₁ hp₂
    rw [hp]
    change BesselPotentialSpace.inclusionLp hs₀ w₁ p * BesselPotentialSpace.inclusionLp hs₀ w₂ p = _
    rw [show BesselPotentialSpace.inclusionLp hs₀ w₁ = (z₁.postcompCLM L₁).toLp 2 from hIncl₁,
      show BesselPotentialSpace.inclusionLp hs₀ w₂ = (z₂.postcompCLM L₂).toLp 2 from hIncl₂,
      hp₁,hp₂]
    rfl

/-- A localized coefficient times two scalar components gives a Schwartz
representative for one term of an angular tensor product. Reinsert the
scalar component by any fixed linear map into the ambient vector space. -/
theorem LinkAtlas.exists_norm_sobolev_chart_cutoff_coefficient_product_le
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) (s : ℕ)
    (hs : (Module.finrank ℝ (Vec l) : ℝ) < 2 * (s : ℝ))
    {K : Set (Vec l)} (hK : IsCompact K) (hKi : K ⊆ (A.param i).source)
    (χ : 𝓢(Vec l, ℂ)) (hχ : tsupport χ ⊆ K) (L₁ L₂ : ComplexVec d →L[ℂ] ℂ)
    (L : ℂ →L[ℂ] ComplexVec d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u₁ u₂ : SmoothNormalSection A) (v₁ v₂ : LinkJetL2 A s),
      (∀ j : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec l)),
        (v₁ j) p = weightedJetComponent A u₁ j p) →
      (∀ j : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec l)),
        (v₂ j) p = weightedJetComponent A u₂ j p) →
      ∀ z₁ z₂ : 𝓢(Vec l, ComplexVec d),
        (∀ p, z₁ p = χ p • euclideanOfReal (u₁.val (A.param i p)).val) →
        (∀ p, z₂ p = χ p • euclideanOfReal (u₂.val (A.param i p)).val) →
        ∀ c : 𝓢(Vec l, ℂ),
          ∃ z : 𝓢(Vec l, ComplexVec d), (∀ p, z p = L (c p * (L₁ (z₁ p) * L₂ (z₂ p)))) ∧
            ‖SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2 z‖ ≤
              C * ‖SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2 c‖ * ‖v₁‖ * ‖v₂‖ := by
  obtain ⟨D,hD,hBound⟩ :=
    A.exists_norm_sobolev_chart_cutoff_component_product_le hsphere i s hs hK hKi χ hχ L₁ L₂
  let m := BesselPotentialSpace.mulCLM hs
  let P := BesselPotentialSpace.postcomp (Vec l) (s : ℝ) 2 L
  let C := (‖P‖ * ‖m‖) * D
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg P.opNorm_nonneg m.opNorm_nonneg) hD
  refine ⟨C,hC,?_⟩
  intro u₁ u₂ v₁ v₂ hv₁ hv₂ z₁ z₂ hz₁ hz₂ c
  let f := z₁.postcompCLM L₁
  let g := z₂.postcompCLM L₂
  let w := SchwartzMap.smulLeftCLM ℂ (f : Vec l → ℂ) g
  let q := SchwartzMap.smulLeftCLM ℂ (c : Vec l → ℂ) w
  let H := SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2 (E := Vec l) (F := ℂ)
  have hProd : ‖H w‖ ≤ D * ‖v₁‖ * ‖v₂‖ := by
    change ‖SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2 w‖ ≤ _
    rw [show _ = _ from toBesselPotentialSpaceCLM_smulLeftCLM_eq_mulCLM hs f g]
    exact (hBound u₁ u₂ v₁ v₂ hv₁ hv₂ z₁ z₂ hz₁ hz₂).1
  have hCoeff : H q = m (H c) (H w) :=
    toBesselPotentialSpaceCLM_smulLeftCLM_eq_mulCLM hs c w
  refine ⟨q.postcompCLM L,?_,?_⟩
  · intro p
    change L (q p) = _
    dsimp only [q, w]
    rw [SchwartzMap.smulLeftCLM_apply_apply c.hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply f.hasTemperateGrowth]
    rfl
  · rw [SchwartzMap.toBesselPotentialSpaceCLM_postcompCLM]
    change ‖P (H q)‖ ≤ C * ‖H c‖ * ‖v₁‖ * ‖v₂‖
    rw [hCoeff]
    calc
      _ ≤ ‖P‖ * ‖m (H c) (H w)‖ := P.le_opNorm _
      _ ≤ ‖P‖ * (‖m (H c)‖ * ‖H w‖) := mul_le_mul_of_nonneg_left ((m (H c)).le_opNorm _) P.opNorm_nonneg
      _ ≤ ‖P‖ * ((‖m‖ * ‖H c‖) * ‖H w‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (m.le_opNorm _) (norm_nonneg _)) P.opNorm_nonneg
      _ ≤ ‖P‖ * ((‖m‖ * ‖H c‖) * (D * ‖v₁‖ * ‖v₂‖)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hProd (mul_nonneg m.opNorm_nonneg (norm_nonneg _))) P.opNorm_nonneg
      _ = _ := by dsimp only [C]; ring

end

end Schauder
