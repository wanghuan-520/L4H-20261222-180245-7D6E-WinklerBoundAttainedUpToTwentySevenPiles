import WinklerProof.Replay

namespace Winkler

/-- An independently generated standard-move witness for order eight. -/
private def waveList : List Swap := [
  (0, 0, 1), (1, 0, 2), (2, 0, 3), (3, 0, 4), (4, 0, 5), (5, 0, 6), (6, 0, 7), (0, 0, 2), (1, 0,
  3), (2, 0, 4), (3, 0, 5), (4, 0, 6), (5, 0, 7), (1, 1, 4), (2, 1, 5), (3, 1, 6), (4, 1, 7),
  (3, 3, 7), (2, 2, 7), (0, 1, 4), (1, 1, 7), (0, 2, 7), (2, 1, 6), (1, 2, 6), (3, 1, 4), (6, 0,
  7), (5, 1, 7), (4, 1, 7), (3, 2, 7), (2, 2, 7), (1, 3, 7), (0, 4, 7), (5, 1, 6), (4, 2, 6),
  (3, 2, 6), (2, 3, 6), (1, 4, 6), (4, 2, 5), (3, 3, 5), (2, 4, 5)
]

theorem solvable_8 : pileSolvable 8 (winklerBound 8) :=
  solvable_of_replay (applyMove := step) step_sound
    (moves := waveList) (by decide +kernel) (by decide +kernel)

end Winkler
