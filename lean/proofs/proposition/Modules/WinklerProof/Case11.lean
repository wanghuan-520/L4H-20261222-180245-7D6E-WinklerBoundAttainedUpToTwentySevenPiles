import WinklerProof.Replay

namespace Winkler

/-- Wave endpoints from Martin Strehler, arXiv:2612.11309v1, Section 5.
Source under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
Transcribed into Lean's wave constructors. -/
private def waveList : List Wave := [
  .left 1 11, .left 1 11, .left 2 10, .right 4 11, .left 2 10, .left 3 8, .right 5 11, .right 7
  10, .left 3 9, .right 5 10, .right 4 9, .right 4 6, .left 6 8
]

theorem solvable_11 : pileSolvable 11 (winklerBound 11) :=
  solvable_of_replay (applyMove := standard) standard_sound
    (moves := (expandWaves waveList)) (by decide +kernel) (by decide +kernel)

end Winkler
