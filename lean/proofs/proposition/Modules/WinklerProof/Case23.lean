import WinklerProof.Replay

namespace Winkler

/-- Wave endpoints from Martin Strehler, arXiv:2612.11309v1, Section 5.
Source under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
Transcribed into Lean's wave constructors. -/
private def waveList : List Wave := [
  .left 1 23, .left 1 23, .left 2 22, .left 2 23, .left 3 21, .left 3 23, .left 4 20, .left 4
  22, .left 5 19, .left 5 23, .left 6 18, .right 12 23, .right 11 23, .right 13 22, .right 10
  22, .right 14 21, .left 7 13, .right 15 20, .left 8 12, .left 9 13, .right 16 19, .right 14
  16, .left 6 15, .right 13 21, .right 12 20, .right 11 19, .left 7 11, .left 8 13, .right 10
  15, .left 9 13, .left 15 18, .left 12 14, .left 13 15, .right 10 13, .left 13 15, .left 14 17,
  .right 15 18
]

theorem solvable_23 : pileSolvable 23 (winklerBound 23) :=
  solvable_of_replay (applyMove := standard) standard_sound
    (moves := (expandWaves waveList)) (by decide +kernel) (by decide +kernel)

end Winkler
