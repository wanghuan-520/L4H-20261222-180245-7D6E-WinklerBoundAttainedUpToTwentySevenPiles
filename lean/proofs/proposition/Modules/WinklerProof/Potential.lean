import WinklerProof.LowerBase

namespace Winkler

open Finset

def orderScore {n : ℕ} (a b : Fin n) : ℤ :=
  if a < b then 1 else if b < a then -1 else 0

def pairScore {n : ℕ} (p q : Multiset (Fin n)) : ℤ :=
  (p.map fun a => (q.map (orderScore a)).sum).sum

theorem pairScore_pair {n : ℕ} (a b c d : Fin n) :
    pairScore (pile (a,b)) (pile (c,d)) =
      orderScore a c + orderScore a d + orderScore b c + orderScore b d := by
  simp [pairScore, pile, add_assoc]

theorem pairScore_left_shuffle {n : ℕ} (a b c d : Fin n) (s : Multiset (Fin n)) :
    pairScore (pile (a,b)) s + pairScore (pile (c,d)) s =
      pairScore (pile (c,b)) s + pairScore (pile (a,d)) s := by
  simp [pairScore, pile]
  ring

theorem pairScore_right_shuffle {n : ℕ} (a b c d : Fin n) (s : Multiset (Fin n)) :
    pairScore s (pile (a,b)) + pairScore s (pile (c,d)) =
      pairScore s (pile (c,b)) + pairScore s (pile (a,d)) := by
  induction s using Multiset.induction with
  | empty => rfl
  | cons e s ih =>
    simp only [pairScore, Multiset.map_cons, Multiset.sum_cons, pile, Multiset.map_zero,
      Multiset.sum_zero, add_zero] at ih ⊢
    linarith

def relative {n : ℕ} (p : PilePosition n) (a b : Fin n) : ℤ :=
  if a < b then pairScore (p a) (p b) else if b < a then pairScore (p b) (p a) else 0

theorem relative_comm {n : ℕ} (p : PilePosition n) (a b : Fin n) :
    relative p a b = relative p b a := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [relative, h, not_lt_of_gt h]
  · rfl
  · simp [relative, h, not_lt_of_gt h]

theorem relative_self {n : ℕ} (p : PilePosition n) (a : Fin n) : relative p a a = 0 := by
  simp [relative]

def potential {n : ℕ} (p : PilePosition n) : ℤ := ∑ a, ∑ b, relative p a b

def outside {n : ℕ} (i j : Fin n) : Finset (Fin n) := (univ.erase i).erase j

theorem mem_outside {n : ℕ} {i j t : Fin n} : t ∈ outside i j ↔ t ≠ i ∧ t ≠ j := by
  simp [outside, and_comm]

theorem sum_split {n : ℕ} (f : Fin n → ℤ) {i j : Fin n} (hij : i ≠ j) :
    (∑ a, f a) = f i + f j + ∑ a ∈ outside i j, f a := by
  have h1 := sum_erase_add (univ : Finset (Fin n)) f (mem_univ i)
  have hj : j ∈ univ.erase i := by simp [hij.symm]
  have h2 := sum_erase_add (univ.erase i) f hj
  change (∑ a ∈ outside i j, f a) + f j = ∑ a ∈ univ.erase i, f a at h2
  linarith

theorem potential_split {n : ℕ} (p : PilePosition n) {i j : Fin n} (hij : i ≠ j) :
    potential p = 2 * relative p i j +
      2 * (∑ t ∈ outside i j, (relative p i t + relative p j t)) +
      ∑ a ∈ outside i j, ∑ b ∈ outside i j, relative p a b := by
  unfold potential
  rw [sum_split _ hij, sum_split (relative p i) hij, sum_split (relative p j) hij]
  have hrest : (∑ a ∈ outside i j, ∑ b, relative p a b) =
      ∑ a ∈ outside i j, (relative p i a + relative p j a +
        ∑ b ∈ outside i j, relative p a b) := by
    refine sum_congr rfl fun a _ => ?_
    rw [sum_split _ hij, relative_comm p a i, relative_comm p a j]
  rw [hrest]
  simp only [sum_add_distrib, relative_self, relative_comm p j i]
  ring

theorem MoveData.i_lt_j {n : ℕ} {p q : PilePosition n} (m : MoveData p q) : m.i < m.j := by
  change m.i.val < m.j.val
  rw [m.adj]
  exact Nat.lt_succ_self _

theorem MoveData.outside_cancel {n : ℕ} {p q : PilePosition n} (m : MoveData p q)
    {t : Fin n} (ht : t ∈ outside m.i m.j) :
    relative p m.i t + relative p m.j t = relative q m.i t + relative q m.j t := by
  obtain ⟨hi,hj⟩ := mem_outside.mp ht
  have hn := m.away t hi hj
  have adj := m.adj
  by_cases hl : t < m.i
  · have hr : t < m.j := hl.trans m.i_lt_j
    simp only [relative, not_lt_of_gt hl, not_lt_of_gt hr, ite_false, ite_true, hl, hr,
      m.left_before, m.right_before, m.left_after, m.right_after, hn]
    exact pairScore_right_shuffle _ _ _ _ _
  · have hr : m.j < t := by
      change ¬ t.val < m.i.val at hl
      change m.j.val < t.val
      have hi' : t.val ≠ m.i.val := fun h => hi (Fin.ext h)
      have hj' : t.val ≠ m.j.val := fun h => hj (Fin.ext h)
      omega
    have hl' : m.i < t := m.i_lt_j.trans hr
    simp only [relative, ite_eq_left hr, ite_eq_left hl', m.left_before, m.right_before,
      m.left_after, m.right_after, hn]
    exact pairScore_left_shuffle _ _ _ _ _

theorem MoveData.potential_change {n : ℕ} {p q : PilePosition n} (m : MoveData p q) :
    potential p - potential q = 2 * (pairScore (p m.i) (p m.j) - pairScore (q m.i) (q m.j)) := by
  have hc : (∑ t ∈ outside m.i m.j, (relative p m.i t + relative p m.j t)) =
      ∑ t ∈ outside m.i m.j, (relative q m.i t + relative q m.j t) :=
    sum_congr rfl fun _ h => m.outside_cancel h
  have hd : (∑ a ∈ outside m.i m.j, ∑ b ∈ outside m.i m.j, relative p a b) =
      ∑ a ∈ outside m.i m.j, ∑ b ∈ outside m.i m.j, relative q a b := by
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    obtain ⟨hi,hj⟩ := mem_outside.mp ha
    obtain ⟨ki,kj⟩ := mem_outside.mp hb
    simp [relative, m.away a hi hj, m.away b ki kj]
  rw [potential_split p m.i_lt_j.ne, potential_split q m.i_lt_j.ne, hc, hd]
  simp only [relative, ite_eq_left m.i_lt_j]
  ring

end Winkler
