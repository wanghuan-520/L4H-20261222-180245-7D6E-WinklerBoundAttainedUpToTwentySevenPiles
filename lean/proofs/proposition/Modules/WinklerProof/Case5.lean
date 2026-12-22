import WinklerProof.Replay

namespace Winkler

/-- A finite witness obtained by standard-move search, matching OEIS A013927. -/
private def waveList : List Swap := [
  (0, 0, 1), (1, 0, 2), (2, 0, 3), (3, 0, 4), (0, 0, 2), (1, 0, 3), (2, 0, 4), (1, 1, 4), (0, 1,
  4), (3, 0, 4), (2, 1, 4), (1, 1, 4), (0, 2, 4), (2, 1, 3), (1, 2, 3)
]

theorem solvable_5 : pileSolvable 5 (winklerBound 5) :=
  solvable_of_replay (applyMove := step) step_sound
    (moves := waveList) (by decide +kernel) (by decide +kernel)

end Winkler
