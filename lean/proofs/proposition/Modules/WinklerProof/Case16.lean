import WinklerProof.Replay

namespace Winkler

/-- Wave endpoints from Martin Strehler, arXiv:2612.11309v1, Section 5.
Source under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
Transcribed into Lean's wave constructors. -/
private def waveList : List Wave := [
  .right 1 16, .right 1 16, .right 1 15, .right 1 15, .left 1 12, .left 1 13, .left 2 11, .right
  6 14, .right 5 14, .right 7 13, .left 3 7, .left 8 11, .left 9 10, .right 5 9, .left 2 7,
  .left 7 12, .right 5 9, .right 4 8, .right 4 7, .right 3 6, .right 10 13, .left 6 12, .left 7
  11, .right 8 10, .left 10 12
]

theorem solvable_16 : pileSolvable 16 (winklerBound 16) :=
  solvable_of_replay (applyMove := standard) standard_sound
    (moves := (expandWaves waveList)) (by decide +kernel) (by decide +kernel)

end Winkler
