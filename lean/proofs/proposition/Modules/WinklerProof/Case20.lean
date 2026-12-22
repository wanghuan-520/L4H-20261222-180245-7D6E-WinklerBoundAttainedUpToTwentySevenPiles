import WinklerProof.Replay

namespace Winkler

/-- Wave endpoints from Martin Strehler, arXiv:2612.11309v1, Section 5.
Source under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
Transcribed into Lean's wave constructors. -/
private def waveList : List Wave := [
  .left 1 20, .left 1 20, .left 2 19, .left 2 20, .left 3 18, .left 3 20, .left 4 17, .left 4
  19, .left 5 16, .right 10 20, .right 9 20, .left 5 18, .left 14 15, .right 12 14, .left 13 16,
  .left 14 19, .right 16 19, .right 10 12, .right 9 14, .right 8 13, .left 6 9, .left 7 10,
  .left 13 16, .right 9 13, .left 6 11, .right 15 19, .left 13 17, .left 7 10, .left 8 12, .left
  9 13, .left 10 13, .left 11 16, .left 12 18, .left 15 18, .right 13 15
]

theorem solvable_20 : pileSolvable 20 (winklerBound 20) :=
  solvable_of_replay (applyMove := standard) standard_sound
    (moves := (expandWaves waveList)) (by decide +kernel) (by decide +kernel)

end Winkler
