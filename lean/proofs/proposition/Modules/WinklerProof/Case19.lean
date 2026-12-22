import WinklerProof.Replay

namespace Winkler

/-- Wave endpoints from Martin Strehler, arXiv:2612.11309v1, Section 5.
Source under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
Transcribed into Lean's wave constructors. -/
private def waveList : List Wave := [
  .right 1 19, .right 1 19, .right 1 18, .right 1 18, .left 1 15, .left 1 16, .left 2 14, .left
  2 17, .left 3 13, .right 8 17, .right 7 17, .right 9 16, .right 10 15, .right 11 14, .left 10
  11, .right 8 9, .right 6 16, .left 4 7, .left 5 8, .right 7 15, .right 6 14, .left 3 9, .left
  4 7, .left 5 8, .left 6 10, .left 11 13, .right 8 12, .left 7 10, .left 8 9, .left 9 11,
  .right 10 13
]

theorem solvable_19 : pileSolvable 19 (winklerBound 19) :=
  solvable_of_replay (applyMove := standard) standard_sound
    (moves := (expandWaves waveList)) (by decide +kernel) (by decide +kernel)

end Winkler
