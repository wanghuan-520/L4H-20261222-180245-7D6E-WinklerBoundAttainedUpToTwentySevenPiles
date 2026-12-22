import WinklerProof.Replay

namespace Winkler

/-- Wave endpoints from Martin Strehler, arXiv:2612.11309v1, Section 5.
Source under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
Transcribed into Lean's wave constructors. -/
private def waveList : List Wave := [
  .left 1 9, .left 1 9, .left 2 8, .left 2 9, .right 5 9, .right 4 9, .left 3 5, .left 3 7,
  .left 4 6, .left 5 8, .left 6 8
]

theorem solvable_9 : pileSolvable 9 (winklerBound 9) :=
  solvable_of_replay (applyMove := standard) standard_sound
    (moves := (expandWaves waveList)) (by decide +kernel) (by decide +kernel)

end Winkler
