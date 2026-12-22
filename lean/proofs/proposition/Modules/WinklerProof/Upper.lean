import WinklerProof.Case2
import WinklerProof.Case3
import WinklerProof.Case4
import WinklerProof.Case5
import WinklerProof.Case7
import WinklerProof.Case8
import WinklerProof.Case9
import WinklerProof.Case10
import WinklerProof.Case11
import WinklerProof.Case12
import WinklerProof.Case13
import WinklerProof.Case14
import WinklerProof.Case15
import WinklerProof.Case16
import WinklerProof.Case17
import WinklerProof.Case18
import WinklerProof.Case19
import WinklerProof.Case20
import WinklerProof.Case21
import WinklerProof.Case22
import WinklerProof.Case23
import WinklerProof.Case25
import WinklerProof.Case27

namespace Winkler

theorem finite_orders_solvable (n : ℕ)
    (hn : (2 ≤ n ∧ n ≤ 23 ∧ n ≠ 6) ∨ n = 25 ∨ n = 27) :
    pileSolvable n (winklerBound n) := by
  rcases hn with ⟨h2, h23, h6⟩ | rfl | rfl
  rotate_left
  · exact solvable_25
  · exact solvable_27
  interval_cases n
  · exact solvable_2
  · exact solvable_3
  · exact solvable_4
  · exact solvable_5
  · omega
  · exact solvable_7
  · exact solvable_8
  · exact solvable_9
  · exact solvable_10
  · exact solvable_11
  · exact solvable_12
  · exact solvable_13
  · exact solvable_14
  · exact solvable_15
  · exact solvable_16
  · exact solvable_17
  · exact solvable_18
  · exact solvable_19
  · exact solvable_20
  · exact solvable_21
  · exact solvable_22
  · exact solvable_23

theorem finite_orders_upper (n : ℕ)
    (hn : (2 ≤ n ∧ n ≤ 23 ∧ n ≠ 6) ∨ n = 25 ∨ n = 27) :
    pileReversalMoves n ≤ winklerBound n :=
  Nat.sInf_le (finite_orders_solvable n hn)

end Winkler
