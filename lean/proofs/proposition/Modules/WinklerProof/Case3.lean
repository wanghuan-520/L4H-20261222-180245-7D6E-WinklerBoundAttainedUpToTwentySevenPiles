import WinklerProof.Replay

namespace Winkler

/-- A finite witness obtained by standard-move search, matching OEIS A013927. -/
private def waveList : List Swap := [
  (0, 0, 1), (1, 0, 2), (0, 0, 2), (1, 0, 2), (0, 1, 2)
]

theorem solvable_3 : pileSolvable 3 (winklerBound 3) :=
  solvable_of_replay (applyMove := step) step_sound
    (moves := waveList) (by decide +kernel) (by decide +kernel)

end Winkler
