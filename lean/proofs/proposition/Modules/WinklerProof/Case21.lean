import WinklerProof.Replay

namespace Winkler

/-- Wave endpoints from Martin Strehler, arXiv:2612.11309v1, Section 5.
Source under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
Transcribed into Lean's wave constructors. -/
private def waveList : List Wave := [
  .left 1 21, .left 1 21, .left 2 20, .left 2 21, .left 3 19, .left 3 21, .left 4 18, .left 4
  20, .left 5 17, .left 5 21, .right 11 21, .right 12 20, .right 11 12, .right 10 21, .left 14
  15, .right 9 14, .right 8 12, .right 10 11, .right 9 10, .right 7 11, .left 10 16, .right 15
  20, .left 11 17, .left 12 16, .right 16 19, .left 14 18, .right 16 19, .right 15 18, .left 6
  8, .left 7 9, .left 8 10, .left 6 11, .left 9 12, .right 11 17, .left 10 13, .right 7 10,
  .left 10 12, .left 11 14, .left 12 16, .right 13 16
]

theorem solvable_21 : pileSolvable 21 (winklerBound 21) :=
  solvable_of_replay (applyMove := standard) standard_sound
    (moves := (expandWaves waveList)) (by decide +kernel) (by decide +kernel)

end Winkler
