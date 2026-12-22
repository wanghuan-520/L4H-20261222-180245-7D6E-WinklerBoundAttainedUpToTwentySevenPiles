import Target

namespace Winkler

abbrev Board (n : ℕ) := Vector (Fin n × Fin n) n
abbrev Swap := ℕ × ℕ × ℕ

def pile {n : ℕ} (cards : Fin n × Fin n) : Multiset (Fin n) :=
  cards.1 ::ₘ cards.2 ::ₘ 0

def position {n : ℕ} (board : Board n) : PilePosition n :=
  fun i => pile board[i.val]

def start (n : ℕ) : Board n := Vector.ofFn fun i => (i, i)

def finish (n : ℕ) : Board n := Vector.ofFn fun i => (i.rev, i.rev)

theorem position_start (n : ℕ) : position (start n) = pileStart n := by
  funext i
  change pile ((start n).get i) = _
  simp [start, pile, pileStart]

theorem position_finish (n : ℕ) : position (finish n) = pileGoal n := by
  funext i
  change pile ((finish n).get i) = _
  simp [finish, pile, pileGoal]

def companion {n : ℕ} (cards : Fin n × Fin n) (x : Fin n) : Option (Fin n) :=
  if cards.1 = x then some cards.2 else if cards.2 = x then some cards.1 else none

theorem companion_spec {n : ℕ} {cards : Fin n × Fin n} {x z : Fin n}
    (h : companion cards x = some z) : x ∈ pile cards ∧ (pile cards).erase x = z ::ₘ 0 := by
  simp only [companion] at h
  split at h
  next hx =>
    obtain rfl := Option.some.inj h
    simp [pile, hx]
  next hx =>
    split at h
    next hy =>
      obtain rfl := Option.some.inj h
      simp [pile, hy, Multiset.erase_cons_tail, hx]
    next =>
      contradiction

def step {n : ℕ} (board : Board n) (m : Swap) : Option (Board n) := do
  let (i, x, y) := m
  if hj : i + 1 < n then
    if hx : x < n then
      if hy : y < n then
        if x = y then none
        else
          have hi : i < n := Nat.lt_of_succ_lt hj
          let x' : Fin n := ⟨x, hx⟩
          let y' : Fin n := ⟨y, hy⟩
          let z ← companion board[i] x'
          let w ← companion board[i+1] y'
          some ((board.set i (y', z)).set (i+1) (x', w))
      else none
    else none
  else none

theorem position_set {n : ℕ} (b : Board n) (i : Fin n) (cards : Fin n × Fin n) :
    position (b.set i.val cards) = Function.update (position b) i (pile cards) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [position]
  · have hij : i.val ≠ j.val := fun e => h (Fin.ext e.symm)
    simp [position, Function.update_of_ne h, Vector.getElem_set_ne _ _ hij]

theorem step_sound {n : ℕ} {board next : Board n} {m : Swap}
    (h : step board m = some next) : pileMove n (position board) (position next) := by
  rcases m with ⟨i,x,y⟩
  simp only [step] at h
  split at h
  next hj =>
    split at h
    next hx =>
      split at h
      next hy =>
        split at h
        · contradiction
        next hxy =>
          have hi : i < n := Nat.lt_of_succ_lt hj
          cases hz : companion board[i] (⟨x,hx⟩ : Fin n) with
          | none => simp [hz] at h
          | some z =>
            cases hw : companion board[i+1] (⟨y,hy⟩ : Fin n) with
            | none => simp [hz, hw] at h
            | some w =>
              simp [hz, hw] at h
              subst next
              have ⟨hzmem, hzerase⟩ := companion_spec hz
              have ⟨hwmem, hwerase⟩ := companion_spec hw
              refine ⟨⟨i,hi⟩, ⟨i+1,hj⟩, rfl, ⟨x,hx⟩, hzmem, ⟨y,hy⟩, hwmem,
                (fun e => hxy (congrArg Fin.val e)), ?_⟩
              rw [position_set (board.set i ((⟨y,hy⟩ : Fin n), z)) ⟨i+1,hj⟩,
                position_set board ⟨i,hi⟩]
              change (position board ⟨i,hi⟩).erase ⟨x,hx⟩ = z ::ₘ 0 at hzerase
              change (position board ⟨i+1,hj⟩).erase ⟨y,hy⟩ = w ::ₘ 0 at hwerase
              rw [hzerase, hwerase]
              rfl
      next => contradiction
    next => contradiction
  next => contradiction

def replay {n : ℕ} {Move : Type} (applyMove : Board n → Move → Option (Board n)) :
    Board n → List Move → Option (Board n)
  | b, [] => some b
  | b, m :: moves => (applyMove b m).bind fun next => replay applyMove next moves

theorem replay_sound {n : ℕ} {Move : Type}
    {applyMove : Board n → Move → Option (Board n)}
    (sound : ∀ {board next m}, applyMove board m = some next →
      pileMove n (position board) (position next))
    {moves : List Move} {board goal : Board n}
    (h : replay applyMove board moves = some goal) :
    ∃ p : ℕ → PilePosition n, p 0 = position board ∧ p moves.length = position goal ∧
      ∀ t < moves.length, pileMove n (p t) (p (t+1)) := by
  induction moves generalizing board with
  | nil =>
    obtain rfl := Option.some.inj h
    exact ⟨fun _ => position board, rfl, rfl, by simp⟩
  | cons m moves ih =>
    cases hs : applyMove board m with
    | none => simp [replay, hs] at h
    | some next =>
      obtain ⟨p, hstart, hfinish, hsteps⟩ := ih (by simpa [replay, hs] using h)
      refine ⟨fun t => Nat.casesOn t (position board) p, rfl, hfinish, ?_⟩
      intro t ht
      cases t with
      | zero =>
        change pileMove n (position board) (p 0)
        rw [hstart]
        exact sound hs
      | succ t => exact hsteps t (Nat.lt_of_succ_lt_succ ht)

theorem solvable_of_replay {n : ℕ} {Move : Type}
    {applyMove : Board n → Move → Option (Board n)}
    (sound : ∀ {board next m}, applyMove board m = some next →
      pileMove n (position board) (position next)) {moves : List Move}
    (hlen : moves.length = winklerBound n)
    (h : replay applyMove (start n) moves = some (finish n)) : pileSolvable n (winklerBound n) := by
  obtain ⟨p, hstart, hfinish, hsteps⟩ := replay_sound sound h
  rw [← hlen]
  exact ⟨p, hstart.trans (position_start n), hfinish.trans (position_finish n), hsteps⟩

/-- In the target's starting-pile labels, the paper's high-left card is the
smaller label and its low-right card is the larger label. -/
def standard (b : Board n) (i : ℕ) : Option (Board n) :=
  if hj : i + 1 < n then
    have hi : i < n := Nat.lt_of_succ_lt hj
    let x := min b[i].1 b[i].2
    let y := max b[i+1].1 b[i+1].2
    if x < y then step b (i, x.val, y.val) else none
  else none

theorem standard_sound {n : ℕ} {b next : Board n} {i : ℕ} (h : standard b i = some next) :
    pileMove n (position b) (position next) := by
  simp only [standard] at h
  split at h
  next =>
    split at h
    · exact step_sound h
    · contradiction
  next => contradiction

inductive Wave where
  | left (a b : ℕ)
  | right (a b : ℕ)

def boundaries : Wave → List ℕ
  | .left a b => (List.range' (a - 1) (b - a)).reverse
  | .right a b => List.range' (a - 1) (b - a)

def expandWaves (waves : List Wave) : List ℕ := waves.flatMap boundaries

end Winkler
