import WinklerProof.Replay

namespace Winkler

/-- Wave endpoints from Martin Strehler, arXiv:2612.11309v1, Section 5.
Source under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
Transcribed into Lean's wave constructors. -/
private def waveList : List Wave := [
  .left 1 13, .left 1 13, .right 2 13, .right 2 13, .left 2 10, .right 5 12, .right 6 11, .right
  4 12, .right 3 6, .left 2 8, .left 6 9, .right 8 11, .left 3 5, .left 3 6, .left 8 10, .right
  5 10, .left 4 7, .left 5 8, .left 7 9
]

theorem solvable_13 : pileSolvable 13 (winklerBound 13) :=
  solvable_of_replay (applyMove := standard) standard_sound
    (moves := (expandWaves waveList)) (by decide +kernel) (by decide +kernel)

end Winkler
