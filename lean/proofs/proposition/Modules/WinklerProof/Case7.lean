import WinklerProof.Replay

namespace Winkler

/-- A finite witness obtained by standard-move search, matching OEIS A013927. -/
private def waveList : List Swap := [
  (0, 0, 1), (0, 0, 1), (1, 0, 2), (2, 0, 3), (3, 0, 4), (4, 0, 5), (5, 0, 6), (1, 0, 3), (2, 0,
  4), (3, 0, 5), (4, 0, 6), (2, 2, 5), (3, 2, 6), (0, 1, 3), (1, 1, 5), (2, 1, 6), (1, 2, 6),
  (0, 1, 6), (5, 0, 6), (4, 2, 6), (3, 1, 6), (2, 2, 6), (1, 1, 6), (0, 3, 6), (4, 1, 5), (3, 2,
  5), (2, 1, 5), (1, 3, 5), (3, 1, 4), (2, 3, 4), (4, 1, 2)
]

theorem solvable_7 : pileSolvable 7 (winklerBound 7) :=
  solvable_of_replay (applyMove := step) step_sound
    (moves := waveList) (by decide +kernel) (by decide +kernel)

end Winkler
