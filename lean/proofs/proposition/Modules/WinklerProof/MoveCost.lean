import WinklerProof.Potential

namespace Winkler

open Finset

noncomputable def flag (P : Prop) : ℤ := by
  classical
  exact if P then 1 else 0

theorem flag_yes {P : Prop} (h : P) : flag P = 1 := by simp [flag, h]

theorem flag_no {P : Prop} (h : ¬ P) : flag P = 0 := by simp [flag, h]

noncomputable def event {n : ℕ} (p q : PilePosition n) (a : Fin n) : ℤ :=
  |flag (homogeneous (q a)) - flag (homogeneous (p a))|

theorem event_nonneg {n : ℕ} (p q : PilePosition n) (a : Fin n) : 0 ≤ event p q a :=
  abs_nonneg _

theorem MoveData.event_left {n : ℕ} {p q : PilePosition n} (m : MoveData p q) :
    event p q m.i = flag (m.z = m.x ∨ m.z = m.y) := by
  rw [event, m.left_before, m.left_after, hom_pair, hom_pair]
  by_cases hx : m.z = m.x
  · have hy : m.y ≠ m.z := fun e => m.different (hx.symm.trans e.symm)
    simp [flag_yes hx.symm, flag_no hy, flag_yes (Or.inl hx : m.z = m.x ∨ m.z = m.y)]
  by_cases hy : m.z = m.y
  · simp [flag_yes hy.symm, flag_no (Ne.symm hx), flag_yes (Or.inr hy : m.z = m.x ∨ m.z = m.y)]
  · simp [flag_no (Ne.symm hx), flag_no (Ne.symm hy), flag_no (not_or_intro hx hy)]

theorem MoveData.event_right {n : ℕ} {p q : PilePosition n} (m : MoveData p q) :
    event p q m.j = flag (m.w = m.x ∨ m.w = m.y) := by
  rw [event, m.right_before, m.right_after, hom_pair, hom_pair]
  by_cases hx : m.w = m.x
  · have hy : m.y ≠ m.w := fun e => m.different (hx.symm.trans e.symm)
    simp [flag_yes hx.symm, flag_no hy, flag_yes (Or.inl hx : m.w = m.x ∨ m.w = m.y)]
  by_cases hy : m.w = m.y
  · simp [flag_yes hy.symm, flag_no (Ne.symm hx), flag_yes (Or.inr hy : m.w = m.x ∨ m.w = m.y)]
  · simp [flag_no (Ne.symm hx), flag_no (Ne.symm hy), flag_no (not_or_intro hx hy)]

theorem MoveData.event_sum {n : ℕ} {p q : PilePosition n} (m : MoveData p q) :
    (∑ a, event p q a) = event p q m.i + event p q m.j := by
  rw [sum_split (event p q) m.i_lt_j.ne]
  have hzero : (∑ a ∈ outside m.i m.j, event p q a) = 0 := by
    refine sum_eq_zero fun a h => ?_
    obtain ⟨hi,hj⟩ := mem_outside.mp h
    simp [event, m.away a hi hj]
  rw [hzero, add_zero]

theorem orderScore_bounds {n : ℕ} (x y : Fin n) :
    -1 ≤ orderScore x y ∧ orderScore x y ≤ 1 := by
  unfold orderScore
  split
  · norm_num
  split <;> norm_num

@[simp] theorem orderScore_self {n : ℕ} (x : Fin n) : orderScore x x = 0 := by
  simp [orderScore]

theorem orderScore_antisymm {n : ℕ} (x y : Fin n) : orderScore x y = - orderScore y x := by
  rcases lt_trichotomy x y with h | rfl | h
  · simp [orderScore, h, not_lt_of_gt h]
  · simp
  · simp [orderScore, h, not_lt_of_gt h]

theorem orderScore_sub_le {n : ℕ} (x y o : Fin n) :
    orderScore x o - orderScore y o ≤ 2 - flag (o = x ∨ o = y) := by
  obtain ⟨hxl,hxu⟩ := orderScore_bounds x o
  obtain ⟨hyl,hyu⟩ := orderScore_bounds y o
  by_cases hx : o = x
  · rw [flag_yes (Or.inl hx : o = x ∨ o = y)]
    subst o
    simp only [orderScore_self] at *
    linarith
  by_cases hy : o = y
  · rw [flag_yes (Or.inr hy : o = x ∨ o = y)]
    subst o
    simp only [orderScore_self] at *
    linarith
  rw [flag_no (not_or_intro hx hy)]
  linarith

theorem MoveData.cost {n : ℕ} {p q : PilePosition n} (m : MoveData p q) :
    potential p - potential q + 2 * (∑ a, event p q a) ≤ 12 := by
  rw [m.potential_change, m.event_sum, m.event_left, m.event_right,
    m.left_before, m.right_before, m.left_after, m.right_after, pairScore_pair, pairScore_pair]
  have hz := orderScore_sub_le m.x m.y m.z
  have hw := orderScore_sub_le m.x m.y m.w
  have hx := (orderScore_bounds m.x m.y).2
  have hy := (orderScore_bounds m.y m.x).1
  rw [orderScore_antisymm m.z m.x, orderScore_antisymm m.z m.y]
  linarith

end Winkler
