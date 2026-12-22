import WinklerProof.Replay

namespace Winkler

/-- Wave endpoints from Martin Strehler, arXiv:2612.11309v1, Section 5.
Source under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
Transcribed into Lean's wave constructors. -/
private def waveList : List Wave := [
  .right 1 15, .right 1 15, .right 2 14, .right 1 14, .left 1 11, .left 1 12, .left 2 10, .right
  6 13, .right 7 12, .left 3 6, .left 3 7, .left 4 7, .right 8 11, .right 7 13, .right 7 12,
  .right 6 11, .left 8 10, .right 5 9, .left 2 6, .left 3 7, .right 6 8, .right 4 10
]

theorem solvable_15 : pileSolvable 15 (winklerBound 15) :=
  solvable_of_replay (applyMove := standard) standard_sound
    (moves := (expandWaves waveList)) (by decide +kernel) (by decide +kernel)

end Winkler
