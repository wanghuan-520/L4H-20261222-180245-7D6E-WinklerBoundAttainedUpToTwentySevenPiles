import WinklerProof.Replay

namespace Winkler

/-- A finite witness obtained by standard-move search, matching OEIS A013927. -/
private def waveList : List Swap := [
  (0, 0, 1), (0, 0, 1), (1, 0, 2), (2, 0, 3), (1, 0, 3), (0, 1, 3), (2, 0, 3), (1, 1, 3), (0, 1,
  3), (1, 1, 2)
]

theorem solvable_4 : pileSolvable 4 (winklerBound 4) :=
  solvable_of_replay (applyMove := step) step_sound
    (moves := waveList) (by decide +kernel) (by decide +kernel)

end Winkler
