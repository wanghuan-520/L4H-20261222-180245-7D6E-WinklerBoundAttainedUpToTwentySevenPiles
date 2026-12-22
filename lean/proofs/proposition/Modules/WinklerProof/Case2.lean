import WinklerProof.Replay

namespace Winkler

/-- A finite witness obtained by standard-move search, matching OEIS A013927. -/
private def waveList : List Swap := [
  (0, 0, 1), (0, 0, 1)
]

theorem solvable_2 : pileSolvable 2 (winklerBound 2) :=
  solvable_of_replay (applyMove := step) step_sound
    (moves := waveList) (by decide +kernel) (by decide +kernel)

end Winkler
