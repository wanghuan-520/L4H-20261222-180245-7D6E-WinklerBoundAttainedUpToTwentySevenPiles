import WinklerProof.Replay

namespace Winkler

/-- Wave endpoints from Martin Strehler, arXiv:2612.11309v1, Section 5.
Source under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
Transcribed into Lean's wave constructors. -/
private def waveList : List Wave := [
  .left 1 22, .left 1 22, .left 2 22, .left 2 22, .left 3 20, .left 3 21, .left 4 19, .left 4
  22, .left 5 18, .left 5 22, .left 6 17, .right 12 22, .right 11 22, .right 13 21, .right 14
  20, .right 15 19, .right 11 13, .right 10 13, .right 9 12, .left 12 15, .right 14 21, .right
  13 20, .right 8 19, .right 8 11, .right 7 15, .left 6 12, .left 10 13, .left 11 14, .right 8
  11, .left 15 17, .left 14 18, .right 7 16, .left 11 13, .left 12 14, .left 16 18, .right 13 16
]

theorem solvable_22 : pileSolvable 22 (winklerBound 22) :=
  solvable_of_replay (applyMove := standard) standard_sound
    (moves := (expandWaves waveList)) (by decide +kernel) (by decide +kernel)

end Winkler
