import WinklerProof.Replay

namespace Winkler

/-- Wave endpoints from Martin Strehler, arXiv:2612.11309v1, Section 5.
Source under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
Transcribed into Lean's wave constructors. -/
private def waveList : List Wave := [
  .right 1 4, .left 2 3, .left 3 5, .left 3 6, .left 4 7, .left 4 8, .left 5 9, .left 5 10,
  .left 6 11, .left 6 12, .left 7 13, .left 7 14, .left 8 15, .left 8 16, .left 9 17, .left 9
  18, .left 10 19, .left 10 20, .left 11 21, .left 11 22, .left 12 23, .left 12 24, .left 13 25,
  .left 1 26, .left 14 27, .right 2 27, .left 5 6, .left 11 13, .left 9 10, .left 6 7, .left 2
  4, .left 7 8, .left 10 11, .right 8 10, .left 4 5, .right 10 12, .left 5 9, .left 6 7, .left 2
  5, .left 7 8, .right 5 7, .right 8 12, .left 4 5, .left 12 13, .left 5 6, .left 1 2, .right 7
  10, .left 6 8, .left 8 9, .left 10 11, .left 7 8, .left 11 12, .right 5 7, .left 8 9, .left 4
  5, .left 9 10, .right 3 5, .left 9 11, .left 5 6, .left 8 9, .right 2 5, .left 2 4, .right 5
  10, .left 6 7, .right 10 12, .left 5 6, .right 7 10, .left 4 5, .left 11 13, .left 3 4, .left
  10 11, .left 4 6, .left 5 7, .right 7 10, .right 6 9, .left 4 8, .right 13 26, .right 13 25,
  .right 12 24, .right 12 23, .right 11 22, .right 11 21, .right 10 20, .right 10 19, .right 9
  18, .right 9 17, .right 8 16, .right 8 15, .right 7 14, .right 7 13, .right 6 12, .right 6 11,
  .right 5 10, .right 5 9, .right 4 8, .right 4 7, .right 3 6, .right 3 5, .right 2 4, .left 1 3
]

theorem solvable_27 : pileSolvable 27 (winklerBound 27) :=
  solvable_of_replay (applyMove := standard) standard_sound
    (moves := (expandWaves waveList)) (by decide +kernel) (by decide +kernel)

end Winkler
