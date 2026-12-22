import WinklerProof.Replay

namespace Winkler

/-- Wave endpoints from Martin Strehler, arXiv:2612.11309v1, Section 5.
Source under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
Transcribed into Lean's wave constructors. -/
private def waveList : List Wave := [
  .left 1 14, .left 1 14, .left 2 13, .left 2 14, .left 3 12, .left 3 14, .right 7 14, .right 8
  13, .right 6 14, .left 9 10, .left 4 8, .right 6 9, .left 9 11, .right 10 13, .left 10 12,
  .right 7 9, .right 5 12, .left 4 6, .left 5 7, .right 6 11, .right 7 10, .left 6 7
]

theorem solvable_14 : pileSolvable 14 (winklerBound 14) :=
  solvable_of_replay (applyMove := standard) standard_sound
    (moves := (expandWaves waveList)) (by decide +kernel) (by decide +kernel)

end Winkler
