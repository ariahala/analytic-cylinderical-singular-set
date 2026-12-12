import Schauder.Analyticity.ProjectedSystem.AreaVariation.ChartAreaCovectorSobolev
import Schauder.Analyticity.ProjectedSystem.AreaVariation.ChartGramBackgroundSobolev
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SobolevChartGramLift

/-! # Exact area increments of analytic chart frames -/

namespace Schauder.Analyticity

open BesselPotentialSpace Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped BesselPotentialSpace ContDiff ENNReal InnerProductSpace NNReal Topology

variable {l d n m : ℕ} {α : ℝ≥0} {Ω : Opens (Vec l)} {K H S : Set (Vec l)}
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

set_option maxHeartbeats 600000 in
/-- The area increment of an analytic represented chart frame has an analytic angular
Sobolev lift. The same cutoff gives the reciprocal density of the fixed model frame. -/
theorem exists_analytic_sobolevChartArea_of_Holder_frame
    (hconv : Convex ℝ (Ω : Set (Vec l))) (hΩK : (Ω : Set (Vec l)) ⊆ K) (hKH : K ⊆ H)
    (hK : IsCompact K) (hKconv : Convex ℝ K) (hH : IsOpen H) (hα : α ≤ 1) (hS : IsOpen S)
    (hSΩ : S ⊆ Ω) (hs : (l : ℝ) < 2 * m)
    (T : CkHolderSpaceOn m α Ω ℝ →L[ℝ] H^{(m : ℝ)}(Vec l)) (χ : Vec l → ℝ)
    (hT : ∀ F, (fun x => inclusionLp (Nat.cast_nonneg m) (T F) x) =ᵐ[volume]
      fun x => ((χ x • F.extend x : ℝ) : ℂ)) (hχ : ∀ x ∈ S, χ x = 1)
    {U : Set P} (hU : IsOpen U) {b₀ : P} (hb₀ : b₀ ∈ U)
    (W : P → Fin n → CkHolderSpaceOn m α Ω (Vec d)) (hW : AnalyticOnNhd ℝ W U)
    (v : P → Fin n → Vec l → Vec d) (hrep : ∀ b ∈ U, ∀ i (x : Ω), W b i x = v b i x)
    (hSmooth : ∀ j, ContDiffOn ℝ (m + 1 : ℕ) (v b₀ j) H)
    (hInd : ∀ x ∈ H, LinearIndependent ℝ (fun j => v b₀ j x)) :
    let c (b : P) (x : Vec l) := (Matrix.gram ℝ (fun j => v b j x)).det
    ∃ (r : ℝ) (F : P → H^{(m : ℝ)}(Vec l)) (aInv : H^{(m : ℝ)}(Vec l)),
      0 < r ∧ ball b₀ r ⊆ U ∧ F b₀ = 0 ∧ AnalyticOnNhd ℝ F (ball b₀ r) ∧
      (∀ᵐ x ∂(volume : Measure (Vec l)).restrict S,
        inclusionLp (Nat.cast_nonneg m) aInv x = ((Real.sqrt (c b₀ x))⁻¹ : ℝ)) ∧
      ∀ b ∈ ball b₀ r, ∀ᵐ x ∂(volume : Measure (Vec l)).restrict S,
        inclusionLp (Nat.cast_nonneg m) (F b) x = ((Real.sqrt (c b x) - Real.sqrt (c b₀ x) : ℝ) : ℂ) := by
  let B (b : P) (x : Vec l) := Matrix.gram ℝ (fun j => v b j x)
  let c (b : P) (x : Vec l) := (B b x).det
  let ρ := Complex.ofRealHom
  let left (x : Vec l) : Matrix (Fin n) (Fin n) ℂ := ρ.mapMatrix ((B b₀ x)⁻¹)
  let base (x : Vec l) : Matrix (Fin n) (Fin n) ℂ := ρ.mapMatrix (B b₀ x)
  let V (b : P) (x : Vec l) : Matrix (Fin n) (Fin n) ℂ := ρ.mapMatrix (B b x - B b₀ x)
  obtain ⟨A,a,aInv,hA,ha,haInv⟩ := exists_cutoffSobolevGramBackground hΩK hKH hK hKconv hH hα
    hS.measurableSet hSΩ T χ hT hχ (fun x j => v b₀ j x) hSmooth hInd
  have hFrame : ∀ b ∈ insert b₀ U, ∀ i (x : Ω), W b i x = v b i x := by
    simpa only [Set.insert_eq_of_mem hb₀] using hrep
  obtain ⟨G,hG₀,hG,hGRep⟩ := exists_cutoffSobolevGramIncrement_of_analytic_Holder_frame
    hconv hα b₀ W hW T χ hT v hFrame
  have hGrep' (b : P) (hb : b ∈ U) : ∀ᵐ x ∂(volume : Measure (Vec l)).restrict S, ∀ i j,
      inclusionLp (Nat.cast_nonneg m) (G b i j) x = V b x i j := by
    filter_upwards [ae_mono (Measure.restrict_mono_set _ hSΩ) (hGRep b hb),
      ae_restrict_mem hS.measurableSet] with x hx hxS
    intro i j
    rw [hx i j, hχ x hxS, one_mul]
    rfl
  have hModel (x : Vec l) (hx : x ∈ S) : left x * base x = 1 ∧ 0 < c b₀ x ∧
      (base x).det = (c b₀ x : ℂ) := by
    have hc : 0 < c b₀ x := (Matrix.posDef_gram_of_linearIndependent (hInd x (hKH (hΩK (hSΩ hx))))).det_pos
    refine ⟨?_,hc,?_⟩
    · dsimp only [left, base]
      rw [← map_mul, Matrix.nonsing_inv_mul _ hc.ne'.isUnit, map_one]
    · exact (ρ.map_det (B b₀ x)).symm
  have hDet (b : P) (_ : b ∈ U) (x : Vec l) (_ : x ∈ S) :
      0 ≤ c b x ∧ (base x + V b x).det = (c b x : ℂ) := by
    refine ⟨(Matrix.posSemidef_gram ℝ _).det_nonneg,?_⟩
    dsimp only [base, V]
    rw [← map_add, add_comm (B b₀ x), sub_add_cancel]
    exact (ρ.map_det (B b x)).symm
  have hSob : finrank ℝ (Vec l) < 2 * (m : ℝ) := by simpa using hs
  obtain ⟨r,F,hr,hrU,hF₀,hF,hFRep⟩ := exists_analytic_chartAreaIncrement_of_gramLift hSob
    (Nat.cast_nonneg m) (hU.mem_nhds hb₀) hS hG₀ hG A a left base V (c b₀) c hA ha hGrep' hModel hDet
  exact ⟨r,F,aInv,hr,hrU,hF₀,hF,haInv,hFRep⟩

end Schauder.Analyticity
