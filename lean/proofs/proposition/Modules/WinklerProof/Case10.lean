import WinklerProof.Replay

namespace Winkler

/-- Wave endpoints from Martin Strehler, arXiv:2612.11309v1, Section 5.
Source under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
Transcribed into Lean's wave constructors. -/
private def waveList : List Wave := [
  .left 1 10, .left 1 10, .left 2 10, .left 2 10, .left 3 8, .right 6 10, .left 4 6, .left 3 8,
  .left 4 9, .left 7 9, .left 8 10, .right 5 8, .left 5 7
]

theorem solvable_10 : pileSolvable 10 (winklerBound 10) :=
  solvable_of_replay (applyMove := standard) standard_sound
    (moves := (expandWaves waveList)) (by decide +kernel) (by decide +kernel)

end Winkler
