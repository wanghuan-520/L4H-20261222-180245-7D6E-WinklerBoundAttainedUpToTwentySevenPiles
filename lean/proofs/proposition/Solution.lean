import Target
import WinklerProof.Upper
import WinklerProof.LowerTotals

/-- Formalizes the finite range in Martin Strehler, arXiv:2612.11309v1, Sections 2 and 5. -/
theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  have hn' : 2 ≤ n := by omega
  have hsol := Winkler.finite_orders_solvable n hn
  have hmin : pileSolvable n (pileReversalMoves n) := by
    exact Nat.sInf_mem (s := {k : ℕ | pileSolvable n k}) ⟨winklerBound n, hsol⟩
  exact le_antisymm (Winkler.finite_orders_upper n hn)
    (Winkler.winkler_lower_of_solvable hn' hmin)
