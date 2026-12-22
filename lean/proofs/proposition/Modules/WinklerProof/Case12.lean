import WinklerProof.Replay

namespace Winkler

/-- Wave endpoints from Martin Strehler, arXiv:2612.11309v1, Section 5.
Source under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
Transcribed into Lean's wave constructors. -/
private def waveList : List Wave := [
  .right 1 12, .right 1 12, .left 1 10, .left 1 11, .left 2 9, .left 3 8, .left 4 7, .left 2 11,
  .right 8 11, .right 7 11, .left 3 8, .left 4 9, .left 8 10, .right 5 8, .left 5 7, .left 7 10
]

theorem solvable_12 : pileSolvable 12 (winklerBound 12) :=
  solvable_of_replay (applyMove := standard) standard_sound
    (moves := (expandWaves waveList)) (by decide +kernel) (by decide +kernel)

end Winkler
