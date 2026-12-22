import WinklerProof.LowerBase

namespace Winkler

open Finset

theorem pile_start_homogeneous {n : ℕ} (a : Fin n) : homogeneous (pileStart n a) :=
  ⟨a, rfl⟩

theorem pile_goal_homogeneous {n : ℕ} (a : Fin n) : homogeneous (pileGoal n a) :=
  ⟨a.rev, rfl⟩

theorem move_keeps_unopened {n : ℕ} {p q : PilePosition n} (m : MoveData p q)
    (a : Fin n) (hp : homogeneous (p a)) (hq : homogeneous (q a)) :
    a ≠ m.i ∧ a ≠ m.j ∧ q a = p a := by
  have hi : a ≠ m.i := fun e => by
    subst a
    exact m.not_both_homogeneous_left hp hq
  have hj : a ≠ m.j := fun e => by
    subst a
    exact m.not_both_homogeneous_right hp hq
  exact ⟨hi, hj, m.away a hi hj⟩

theorem no_card_across_unopened {n : ℕ} {p q : PilePosition n}
    (m : MoveData p q) {a card : Fin n} (_hi : a ≠ m.i) (hj : a ≠ m.j)
    (hp : ∀ t : Fin n, a ≤ t → card ∉ p t) :
    ∀ t : Fin n, a ≤ t → card ∉ q t := by
  intro t ht
  by_cases ti : t = m.i
  · subst t
    have h := m.adj
    have hright : a ≤ m.j := by
      change a.val ≤ m.i.val at ht
      change a.val ≤ m.j.val
      omega
    have hleft := hp m.i ht
    have hright' := hp m.j hright
    rw [m.left_before, pile, Multiset.mem_cons, Multiset.mem_cons] at hleft
    rw [m.right_before, pile, Multiset.mem_cons, Multiset.mem_cons] at hright'
    rw [m.left_after, pile, Multiset.mem_cons, Multiset.mem_cons]
    tauto
  by_cases tj : t = m.j
  · subst t
    have h := m.adj
    have hj' : a.val ≠ m.j.val := fun e => hj (Fin.ext e)
    have hleft : a ≤ m.i := by
      change a.val ≤ m.j.val at ht
      change a.val ≤ m.i.val
      omega
    have hleft' := hp m.i hleft
    have hright := hp m.j ht
    rw [m.left_before, pile, Multiset.mem_cons, Multiset.mem_cons] at hleft'
    rw [m.right_before, pile, Multiset.mem_cons, Multiset.mem_cons] at hright
    rw [m.right_after, pile, Multiset.mem_cons, Multiset.mem_cons]
    tauto
  rw [m.away t ti tj]
  exact hp t ht

theorem all_piles_open {n k : ℕ} (hn : 2 ≤ n) {p : ℕ → PilePosition n}
    (run : pileRun n k p) (a : Fin n) : ∃ t ≤ k, ¬homogeneous (p t a) := by
  by_contra hnone
  push Not at hnone
  have noMove : ∀ t < k, ∃ m : MoveData (p t) (p (t+1)), a ≠ m.i ∧ a ≠ m.j ∧ p (t+1) a = p t a := by
    intro t ht
    obtain ⟨m⟩ := moveData (run.2.2 t ht) (run_card_two run t (Nat.le_of_lt ht))
    exact ⟨m, move_keeps_unopened m a (hnone t (Nat.le_of_lt ht)) (hnone (t+1) (Nat.succ_le_of_lt ht))⟩
  let bottom : Fin n := ⟨0, by omega⟩
  by_cases ha : a.val = 0
  · have same (t : ℕ) (ht : t ≤ k) : p t a = p 0 a := by
      induction t with
      | zero => rfl
      | succ t ih =>
        have htk : t < k := Nat.lt_of_succ_le ht
        obtain ⟨_, _, _, h⟩ := noMove t htk
        exact h.trans (ih (Nat.le_of_lt htk))
    have h := same k le_rfl
    rw [run.1, run.2.1] at h
    change pile (a.rev,a.rev) = pile (a,a) at h
    have hm : a.rev ∈ pile (a,a) := h ▸ (by simp [pile])
    have he : a.rev = a := by simpa [pile] using hm
    have hv := congrArg Fin.val he
    simp [Fin.val_rev, ha] at hv
    omega
  · have absent (t : ℕ) (ht : t ≤ k) : ∀ b : Fin n, a ≤ b → bottom ∉ p t b := by
      induction t with
      | zero =>
        intro b hb
        rw [run.1]
        have hne : bottom ≠ b := fun eq => by
          have e : b.val = 0 := (congrArg Fin.val eq).symm
          change a.val ≤ b.val at hb
          omega
        change bottom ∉ pile (b,b)
        simpa [pile] using hne
      | succ t ih =>
        have htk : t < k := Nat.lt_of_succ_le ht
        obtain ⟨m, hi, hj, _⟩ := noMove t htk
        exact no_card_across_unopened m hi hj (ih (Nat.le_of_lt htk))
    have htop : a ≤ bottom.rev := by
      change a.val ≤ bottom.rev.val
      simp [Fin.val_rev, bottom]
      omega
    have habs := absent k le_rfl bottom.rev htop
    rw [run.2.1] at habs
    change bottom ∉ pile (bottom.rev.rev,bottom.rev.rev) at habs
    exact habs (by simp [pile, Fin.rev_rev])

end Winkler
