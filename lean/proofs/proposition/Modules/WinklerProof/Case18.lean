import WinklerProof.Replay

namespace Winkler

/-- Wave endpoints from Martin Strehler, arXiv:2612.11309v1, Section 5.
Source under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
Transcribed into Lean's wave constructors. -/
private def waveList : List Wave := [
  .right 1 18, .right 1 18, .right 2 17, .right 1 17, .right 3 16, .right 1 16, .left 1 12,
  .left 1 13, .left 2 11, .left 2 14, .right 8 15, .left 10 11, .left 11 12, .right 7 8, .right
  13 14, .right 12 13, .right 6 15, .right 9 14, .right 5 14, .right 4 7, .left 3 6, .left 3 9,
  .left 6 7, .left 7 10, .left 4 12, .right 6 9, .right 5 8, .left 8 11, .right 11 13, .left 9
  12
]

theorem solvable_18 : pileSolvable 18 (winklerBound 18) :=
  solvable_of_replay (applyMove := standard) standard_sound
    (moves := (expandWaves waveList)) (by decide +kernel) (by decide +kernel)

end Winkler
