import Schauder.Geometry.Link.Jacobi.LinkGlobalJacobiEstimate
import Schauder.Geometry.Link.Charts.LinkIntrinsicAtlas

/-! The geometric elliptic constant can be fixed before choosing an atlas. -/

namespace Schauder

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- For the fixed embedded link, a single constant works for the
covariant elliptic estimate in every regular embedded atlas. -/
theorem exists_uniform_global_shiftedJacobi_elliptic_estimate
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (shift : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : LinkAtlas l Γ) (u v : SmoothNormalSection A),
      (∀ (i : Fin A.count) (p : (A.param i).source), (v.val ((A.param i) p.val)).val =
        shift • (u.val ((A.param i) p.val)).val - linkJacobiAt A u i p) →
      Real.sqrt (linkSobolevNormSq A (m + 2) u) ≤
        C * (Real.sqrt (linkSobolevNormSq A m v) + Real.sqrt (linkSobolevNormSq A 0 u)) := by
  classical
  by_cases h : Nonempty (LinkAtlas l Γ)
  · obtain ⟨B⟩ := h
    obtain ⟨C, hC, hB⟩ := B.exists_global_shiftedJacobi_elliptic_estimate hsphere shift m
    refine ⟨C, hC, ?_⟩
    intro A u v hJacobi
    let uB := A.rechartSmoothNormalSection B u
    let vB := A.rechartSmoothNormalSection B v
    have hJacobiB (j : Fin B.count) (q : (B.param j).source) :
        (vB.val ((B.param j) q.val)).val =
          shift • (uB.val ((B.param j) q.val)).val - linkJacobiAt B uB j q := by
      let θ : Γ := (B.param j) q.val
      obtain ⟨i, hi⟩ := A.covers θ
      let p : (A.param i).source :=
        ⟨(A.param i).symm θ, (A.param i).map_target hi⟩
      have he : (A.param i) p.val = (B.param j) q.val := (A.param i).right_inv hi
      calc
        _ = (v.val ((A.param i) p.val)).val :=
          congrArg (fun θ : Γ => (v.val θ).val) he.symm
        _ = shift • (u.val ((A.param i) p.val)).val - linkJacobiAt A u i p := hJacobi i p
        _ = _ := A.shiftedJacobiAt_eq_for_other_atlas B hsphere u i j p q he shift
    rw [A.linkSobolevNormSq_eq_for_other_atlas B hsphere u (m + 2),
      A.linkSobolevNormSq_eq_for_other_atlas B hsphere v m,
      A.linkSobolevNormSq_eq_for_other_atlas B hsphere u 0]
    exact hB uB vB hJacobiB
  · exact ⟨0, le_rfl, fun A => (h ⟨A⟩).elim⟩

end Schauder
