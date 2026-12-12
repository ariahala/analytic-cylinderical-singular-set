import Schauder.Geometry.Link.Charts.LinkCharts

namespace Schauder

theorem linkChartJet_eqOn_of_zero_eqOn {l d : ℕ} {Γ : Set (Vec d)}
    (x : Vec l → Γ) (u v : NormalSection Γ) {U : Set (Vec l)}
    (hU : IsOpen U)
    (h₀ : ∀ p ∈ U, ∀ I : Fin 0 → Fin l,
      linkChartJet x u 0 p I = linkChartJet x v 0 p I)
    (j : ℕ) :
    ∀ p ∈ U, ∀ I : Fin j → Fin l,
      linkChartJet x u j p I = linkChartJet x v j p I := by
  induction j with
  | zero =>
      exact h₀
  | succ j ih =>
      intro p hp I
      let J : Fin j → Fin l := fun b => I b.succ
      have hEq : Filter.EventuallyEq (nhds p)
          (fun q => linkChartJet x u j q J)
          (fun q => linkChartJet x v j q J) := by
        filter_upwards [hU.mem_nhds hp] with q hq
        exact ih q hq J
      have hd :
          fderiv ℝ (fun q => linkChartJet x u j q J) p =
            fderiv ℝ (fun q => linkChartJet x v j q J) p := by
        apply Filter.EventuallyEq.fderiv_eq
        exact hEq
      have hpartial :
          chartPartial (I 0) (fun q => linkChartJet x u j q J) p =
            chartPartial (I 0) (fun q => linkChartJet x v j q J) p := by
        unfold chartPartial
        rw [hd]
      dsimp only [J] at hpartial
      simp only [linkChartJet]
      rw [hpartial]
      congr 1
      refine Finset.sum_congr rfl (fun b _ => ?_)
      refine Finset.sum_congr rfl (fun a _ => ?_)
      exact congrArg (fun w : Vec d => linkChristoffel x p (I 0) (J b) a • w)
        (ih p hp (Function.update J b a))

end Schauder
