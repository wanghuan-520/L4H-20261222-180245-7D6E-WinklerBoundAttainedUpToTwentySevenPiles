import WinklerProof.Replay

namespace Winkler

/-- Wave endpoints from Martin Strehler, arXiv:2612.11309v1, Section 5.
Source under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
Transcribed into Lean's wave constructors. -/
private def waveList : List Wave := [
  .right 1 25, .left 1 25, .right 2 25, .left 1 23, .right 4 24, .right 2 24, .right 5 23,
  .right 3 23, .right 6 22, .right 2 22, .left 2 16, .left 2 18, .left 3 15, .left 3 19, .right
  11 21, .left 4 13, .left 5 12, .right 13 20, .right 14 19, .left 6 11, .left 13 14, .left 7
  12, .left 14 15, .left 4 13, .left 15 16, .left 11 14, .left 5 17, .left 6 18, .left 11 15,
  .right 8 11, .left 15 17, .left 15 18, .left 16 19, .right 13 16, .right 18 21, .left 16 20,
  .left 17 19, .right 14 17, .right 12 16, .left 7 14, .right 8 11, .left 8 15, .right 12 15,
  .left 11 12
]

theorem solvable_25 : pileSolvable 25 (winklerBound 25) :=
  solvable_of_replay (applyMove := standard) standard_sound
    (moves := (expandWaves waveList)) (by decide +kernel) (by decide +kernel)

end Winkler
