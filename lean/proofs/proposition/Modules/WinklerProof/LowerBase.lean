import WinklerProof.Replay

namespace Winkler

open Finset

def homogeneous {n : ℕ} (s : Multiset (Fin n)) : Prop := ∃ c, s = pile (c,c)

theorem hom_pair {n : ℕ} (x y : Fin n) : homogeneous (pile (x,y)) ↔ x = y := by
  constructor
  · rintro ⟨c, h⟩
    have hx : x ∈ pile (c,c) := h ▸ (by simp [pile])
    have hy : y ∈ pile (c,c) := h ▸ (by simp [pile])
    simp [pile] at hx hy
    exact hx.trans hy.symm
  · rintro rfl
    exact ⟨x, rfl⟩

theorem pile_card_two {n : ℕ} (x y : Fin n) : (pile (x,y)).card = 2 := by
  simp [pile]

theorem companion_exists {n : ℕ} {s : Multiset (Fin n)} {x : Fin n}
    (hcard : s.card = 2) (hx : x ∈ s) : ∃ z, s = pile (x,z) ∧ s.erase x = z ::ₘ 0 := by
  have hc : (s.erase x).card = 1 := by
    simp [Multiset.card_erase_of_mem hx, hcard]
  obtain ⟨z, hz⟩ := Multiset.card_eq_one.mp hc
  have hz' : s.erase x = z ::ₘ 0 := hz
  exact ⟨z, by rw [pile, ← hz', Multiset.cons_erase hx], hz'⟩

/-- Local description of a move with its two stationary cards. -/
structure MoveData {n : ℕ} (p q : PilePosition n) where
  i : Fin n
  j : Fin n
  adj : j.val = i.val + 1
  x : Fin n
  y : Fin n
  z : Fin n
  w : Fin n
  different : x ≠ y
  left_before : p i = pile (x,z)
  right_before : p j = pile (y,w)
  left_after : q i = pile (y,z)
  right_after : q j = pile (x,w)
  away : ∀ a, a ≠ i → a ≠ j → q a = p a

theorem moveData {n : ℕ} {p q : PilePosition n} (moves : pileMove n p q)
    (card : ∀ a, (p a).card = 2) : Nonempty (MoveData p q) := by
  rcases moves with ⟨i,j,hij,x,hx,y,hy,hxy,rfl⟩
  obtain ⟨z,hz,ez⟩ := companion_exists (card i) hx
  obtain ⟨w,hw,ew⟩ := companion_exists (card j) hy
  have ij : i ≠ j := fun eq => by have := congrArg Fin.val eq; omega
  refine ⟨⟨i,j,hij,x,y,z,w,hxy,hz,hw,?_,?_,?_⟩⟩
  · simp [Function.update_of_ne ij, ez, pile]
  · simp [ew, pile]
  · intro a ai aj
    rw [Function.update_of_ne aj, Function.update_of_ne ai]

theorem MoveData.card_after {n : ℕ} {p q : PilePosition n} (m : MoveData p q)
    (card : ∀ a, (p a).card = 2) (a : Fin n) : (q a).card = 2 := by
  by_cases ai : a = m.i
  · subst a
    rw [m.left_after, pile_card_two]
  by_cases aj : a = m.j
  · subst a
    rw [m.right_after, pile_card_two]
  rw [m.away a ai aj]
  exact card a

theorem run_card_two {n k : ℕ} {p : ℕ → PilePosition n} (run : pileRun n k p) :
    ∀ t ≤ k, ∀ a, (p t a).card = 2 := by
  intro t
  induction t with
  | zero =>
    intro _ a
    rw [run.1]
    change (pile (a,a)).card = 2
    exact pile_card_two a a
  | succ t ih =>
    intro ht
    have hc := ih (Nat.le_of_lt (Nat.lt_of_succ_le ht))
    obtain ⟨m⟩ := moveData (run.2.2 t (Nat.lt_of_succ_le ht)) hc
    exact m.card_after hc

theorem MoveData.not_both_homogeneous_left {n : ℕ} {p q : PilePosition n} (m : MoveData p q)
    (hp : homogeneous (p m.i)) (hq : homogeneous (q m.i)) : False := by
  rw [m.left_before, hom_pair] at hp
  rw [m.left_after, hom_pair] at hq
  exact m.different (hp.trans hq.symm)

theorem MoveData.not_both_homogeneous_right {n : ℕ} {p q : PilePosition n} (m : MoveData p q)
    (hp : homogeneous (p m.j)) (hq : homogeneous (q m.j)) : False := by
  rw [m.right_before, hom_pair] at hp
  rw [m.right_after, hom_pair] at hq
  exact m.different (hq.trans hp.symm)

end Winkler
