import WinklerProof.Replay

namespace Winkler

/-- Wave endpoints from Martin Strehler, arXiv:2612.11309v1, Section 5.
Source under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
Transcribed into Lean's wave constructors. -/
private def waveList : List Wave := [
  .right 1 4, .left 2 3, .left 3 5, .left 3 6, .left 4 7, .left 4 8, .left 5 9, .left 5 10,
  .left 6 11, .left 6 12, .left 7 13, .left 7 14, .left 8 15, .left 1 16, .left 2 7, .left 3 6,
  .left 4 5, .left 5 8, .right 6 8, .left 8 17, .right 9 17, .left 5 8, .right 6 8, .left 3 5,
  .right 4 6, .right 2 7, .right 1 16, .right 8 15, .right 7 14, .right 7 13, .right 6 12,
  .right 6 11, .right 5 10, .right 5 9, .right 4 8, .right 4 7, .right 3 6, .right 3 5, .right 2
  4, .left 1 3
]

theorem solvable_17 : pileSolvable 17 (winklerBound 17) :=
  solvable_of_replay (applyMove := standard) standard_sound
    (moves := (expandWaves waveList)) (by decide +kernel) (by decide +kernel)

end Winkler
