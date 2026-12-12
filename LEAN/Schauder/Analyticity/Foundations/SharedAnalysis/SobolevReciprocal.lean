import TauCeti.Analysis.Sobolev.BesselPotential.PowerSeries

/-! # The reciprocal near one in the scalar Sobolev algebra -/

namespace Schauder.Analyticity

open Filter MeasureTheory Module TemperedDistribution
open scoped BesselPotentialSpace Distributions SchwartzMap Topology

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private def reciprocalCoeff (n : ℕ) : ℂ := (-1) ^ (n + 1)

private theorem norm_reciprocalCoeff (n : ℕ) : ‖reciprocalCoeff n‖ = 1 := by
  simp [reciprocalCoeff, norm_pow]

private theorem hasSum_reciprocalSubOne {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => reciprocalCoeff n * z ^ (n + 1)) ((1 + z)⁻¹ - 1) := by
  have hneg : ‖-z‖ < 1 := by simpa only [norm_neg] using hz
  have hne : 1 + z ≠ 0 := by
    intro h
    have he : z = -1 := by linear_combination h
    simp [he] at hz
  have hgeom := (hasSum_geometric_of_norm_lt_one hneg).mul_left (-z)
  have hval : -z * (1 - (-z))⁻¹ = (1 + z)⁻¹ - 1 := by
    rw [sub_neg_eq_add]
    field_simp [hne]
    ring
  rw [hval] at hgeom
  convert hgeom using 1
  funext n
  unfold reciprocalCoeff
  rw [← mul_pow, neg_one_mul, pow_succ']

private theorem hasSum_weightedGeometric {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * r ^ n) (1 / (1 - r) ^ 2) := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr]
  simpa only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one] using
    hasSum_choose_mul_geometric_of_norm_lt_one 1 hnorm

/-- On a sufficiently small ball of the scalar (H^s) algebra, the
reciprocal minus its constant term has norm at most twice the input norm
and Lipschitz constant at most four. The same smallness constant works for
both conclusions, and the representatives agree almost everywhere. -/
theorem exists_sobolev_reciprocalSubOne_bounds {s : ℝ} (hs : finrank ℝ E < 2 * s) :
    ∃ C : ℝ, 0 < C ∧
      (∀ {u : Lp ℂ 2 (volume : Measure E)} (hu : MemSobolev s 2 (u : 𝓢'(E, ℂ))),
        C * ‖hu.toBesselPotentialSpace‖ ≤ 1 / 2 →
        ∃ v : Lp ℂ 2 (volume : Measure E),
          v =ᵐ[volume] (fun x => (1 + u x)⁻¹ - 1) ∧
          ∃ hv : MemSobolev s 2 (v : 𝓢'(E, ℂ)),
            ‖hv.toBesselPotentialSpace‖ ≤ 2 * ‖hu.toBesselPotentialSpace‖) ∧
      (∀ {u w : Lp ℂ 2 (volume : Measure E)}
        (hu : MemSobolev s 2 (u : 𝓢'(E, ℂ))) (hw : MemSobolev s 2 (w : 𝓢'(E, ℂ))),
        C * ‖hu.toBesselPotentialSpace‖ ≤ 1 / 2 → C * ‖hw.toBesselPotentialSpace‖ ≤ 1 / 2 →
        ∀ {v z : Lp ℂ 2 (volume : Measure E)}
          (hv : MemSobolev s 2 (v : 𝓢'(E, ℂ))) (hz : MemSobolev s 2 (z : 𝓢'(E, ℂ))),
          v =ᵐ[volume] (fun x => (1 + u x)⁻¹ - 1) →
          z =ᵐ[volume] (fun x => (1 + w x)⁻¹ - 1) →
          ‖hv.toBesselPotentialSpace - hz.toBesselPotentialSpace‖ ≤
            4 * ‖hu.toBesselPotentialSpace - hw.toBesselPotentialSpace‖) := by
  obtain ⟨Cp, hCp, hp⟩ := TemperedDistribution.exists_hasSum_mul_pow (E := E) hs
  obtain ⟨Cl, hCl, hl⟩ := TemperedDistribution.exists_norm_toBesselPotentialSpace_sub_le_of_hasSum_mul_pow
    (E := E) hs
  obtain ⟨Cs, _, hsup⟩ := TemperedDistribution.exists_forall_ae_norm_le_mul_norm_toBesselPotentialSpace
    (E := E) (F := ℂ) hs
  let C := max 1 (max Cp (max Cl Cs))
  have hC : 0 < C := (by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _)
  have hpC : Cp ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hlC : Cl ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hsC : Cs ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hsmall {u : Lp ℂ 2 (volume : Measure E)} (hu : MemSobolev s 2 (u : 𝓢'(E, ℂ)))
      (huC : C * ‖hu.toBesselPotentialSpace‖ ≤ 1 / 2) : ∀ᵐ x ∂volume, ‖u x‖ < 1 := by
    filter_upwards [hsup hu] with x hx
    exact (hx.trans ((mul_le_mul_of_nonneg_right hsC (norm_nonneg _)).trans huC)).trans_lt (by norm_num)
  refine ⟨C,hC,?_,?_⟩
  · intro u hu huC
    have hx₀ : 0 ≤ Cp * ‖hu.toBesselPotentialSpace‖ := mul_nonneg hCp (norm_nonneg _)
    have hx₂ : Cp * ‖hu.toBesselPotentialSpace‖ ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right hpC (norm_nonneg _)).trans huC
    have hx₁ : Cp * ‖hu.toBesselPotentialSpace‖ < 1 := hx₂.trans_lt (by norm_num)
    have hsum := summable_geometric_of_lt_one hx₀ hx₁
    obtain ⟨v, hseries, hv, hnorm⟩ := hp hu (a := reciprocalCoeff)
      (by simpa only [norm_reciprocalCoeff, one_mul] using hsum)
    refine ⟨v,?_,hv,?_⟩
    · filter_upwards [hseries, hsmall hu huC] with x hseries hx
      exact hseries.unique (hasSum_reciprocalSubOne hx)
    · have hmajorant : (∑' n, (Cp * ‖hu.toBesselPotentialSpace‖) ^ n) ≤ 2 := by
        calc
          _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n :=
            Summable.tsum_le_tsum (fun n => pow_le_pow_left₀ hx₀ hx₂ n) hsum
              (summable_geometric_of_lt_one (by norm_num) (by norm_num))
          _ = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      rw [mul_comm (2 : ℝ)]
      exact hnorm.trans (mul_le_mul_of_nonneg_left (by
        simpa only [norm_reciprocalCoeff, one_mul] using hmajorant) (norm_nonneg _))
  · intro u w hu hw huC hwC v z hv hz hvu hzw
    let R := max ‖hu.toBesselPotentialSpace‖ ‖hw.toBesselPotentialSpace‖
    have hR : 0 ≤ R := (norm_nonneg _).trans (le_max_left _ _)
    have hCR : C * R ≤ 1 / 2 := by
      dsimp only [R]
      rw [mul_max_of_nonneg _ _ hC.le]
      exact max_le huC hwC
    have hx₀ : 0 ≤ Cl * R := mul_nonneg hCl hR
    have hx₂ : Cl * R ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hlC hR).trans hCR
    have hx₁ : Cl * R < 1 := hx₂.trans_lt (by norm_num)
    have hsum := hasSum_weightedGeometric hx₀ hx₁
    have h := hl hu hw (le_max_left _ _) (le_max_right _ _) (a := reciprocalCoeff)
      (by simpa only [norm_reciprocalCoeff, one_mul] using hsum.summable) hv hz
      (by filter_upwards [hvu, hsmall hu huC] with x he hx; rw [he]; exact hasSum_reciprocalSubOne hx)
      (by filter_upwards [hzw, hsmall hw hwC] with x he hx; rw [he]; exact hasSum_reciprocalSubOne hx)
    have hhalf := hasSum_weightedGeometric (r := 1 / 2) (by norm_num) (by norm_num)
    have hmajorant : (∑' n : ℕ, ((n : ℝ) + 1) * (Cl * R) ^ n) ≤ 4 := by
      calc
        _ ≤ ∑' n : ℕ, ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n :=
          Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx₀ hx₂ n)
            (by positivity)) hsum.summable hhalf.summable
        _ = 4 := by rw [hhalf.tsum_eq]; norm_num
    exact h.trans (mul_le_mul_of_nonneg_right (by
      simpa only [norm_reciprocalCoeff, one_mul] using hmajorant) (norm_nonneg _))

/-- The pointwise reciprocal of a real representative, minus its constant
term, is again in the real Sobolev space under the same smallness bound. -/
theorem exists_mem_realSobolevFunctions_reciprocalSubOne {s : ℝ} (hs : finrank ℝ E < 2 * s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : E → ℝ} {u : Lp ℂ 2 (volume : Measure E)}
      (hu : MemSobolev s 2 (u : 𝓢'(E, ℂ))),
      u =ᵐ[volume] (fun x => (f x : ℂ)) → C * ‖hu.toBesselPotentialSpace‖ ≤ 1 / 2 →
      (fun x => (1 + f x)⁻¹ - 1) ∈ realSobolevFunctions E s 2 := by
  obtain ⟨C,hC,hex,_⟩ := exists_sobolev_reciprocalSubOne_bounds (E := E) hs
  refine ⟨C,hC,?_⟩
  intro f u hu huf hsmall
  obtain ⟨v,hv,hvs,_⟩ := hex hu hsmall
  apply mem_realSobolevFunctions_of_ae_eq_ofReal hvs
  filter_upwards [hv, huf] with x hx hux
  rw [hx, hux]
  norm_cast

end Schauder.Analyticity
