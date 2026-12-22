import WinklerProof.MoveCost
import WinklerProof.LowerEvents

namespace Winkler

/-! The integer potential and pile-opening argument formalize Martin Strehler,
arXiv:2612.11309v1, Section 2, Theorem 3, crediting Peter Winkler's bound. -/
open Finset

theorem relative_start {n : ℕ} (a b : Fin n) :
    relative (pileStart n) a b = if a = b then 0 else 4 := by
  rcases lt_trichotomy a b with h | rfl | h
  · have hne : a ≠ b := h.ne
    unfold relative
    simp only [ite_eq_left h, ite_eq_right hne]
    change pairScore (pile (a,a)) (pile (b,b)) = 4
    rw [pairScore_pair]
    simp [orderScore, h]
  · simp [relative]
  · rw [relative_comm]
    have hne : a ≠ b := h.ne.symm
    unfold relative
    simp only [ite_eq_left h, ite_eq_right hne, ite_eq_right (not_lt_of_gt h)]
    change pairScore (pile (b,b)) (pile (a,a)) = 4
    rw [pairScore_pair]
    simp [orderScore, h]

theorem relative_goal {n : ℕ} (a b : Fin n) :
    relative (pileGoal n) a b = if a = b then 0 else -4 := by
  rcases lt_trichotomy a b with h | rfl | h
  · have hrev : b.rev < a.rev := by
      change a.val < b.val at h
      change b.rev.val < a.rev.val
      simp only [Fin.val_rev]
      omega
    simp only [relative, ite_eq_left h, ite_eq_right h.ne]
    change pairScore (pile (a.rev,a.rev)) (pile (b.rev,b.rev)) = -4
    rw [pairScore_pair]
    simp [orderScore, hrev, not_lt_of_gt hrev]
  · simp [relative]
  · have hrev : a.rev < b.rev := by
      change b.val < a.val at h
      change a.rev.val < b.rev.val
      simp only [Fin.val_rev]
      omega
    simp only [relative, ite_eq_right (not_lt_of_gt h), ite_eq_left h, ite_eq_right h.ne.symm]
    change pairScore (pile (b.rev,b.rev)) (pile (a.rev,a.rev)) = -4
    rw [pairScore_pair]
    simp [orderScore, hrev, not_lt_of_gt hrev]

theorem sum_off_diag {n : ℕ} (a : Fin n) (c : ℤ) :
    (∑ b : Fin n, if a = b then 0 else c) = ((n : ℤ) - 1) * c := by
  have h : (∑ b : Fin n, if a = b then 0 else c) =
      ∑ b ∈ (univ : Finset (Fin n)).erase a, c := by
    calc
      _ = (∑ b ∈ (univ : Finset (Fin n)).erase a, if a = b then (0 : ℤ) else c) + 0 := by simp
      _ = _ := by
        rw [add_zero]
        exact sum_congr rfl fun b hb => ite_eq_right ((mem_erase.mp hb).1.symm)
  rw [h, sum_const, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : 1 ≤ n := by have := a.isLt; omega
  rw [Int.ofNat_sub hn]
  norm_num

theorem potential_start (n : ℕ) : potential (pileStart n) = 4 * (n : ℤ) * ((n : ℤ)-1) := by
  unfold potential
  simp only [relative_start, sum_off_diag, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem potential_goal (n : ℕ) : potential (pileGoal n) = -4 * (n : ℤ) * ((n : ℤ)-1) := by
  unfold potential
  simp only [relative_goal, sum_off_diag, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem pile_event_total {n k : ℕ} (hn : 2 ≤ n) {p : ℕ → PilePosition n} (run : pileRun n k p)
    (a : Fin n) : (2 : ℤ) ≤ ∑ t ∈ range k, event (p t) (p (t+1)) a := by
  obtain ⟨t, ht, hnot⟩ := all_piles_open hn run a
  have h0 : flag (homogeneous (p 0 a)) = 1 := flag_yes (run.1 ▸ pile_start_homogeneous a)
  have hk : flag (homogeneous (p k a)) = 1 := flag_yes (run.2.1 ▸ pile_goal_homogeneous a)
  have hm := flag_no hnot
  let f := fun i => flag (homogeneous (p i a))
  have hpre' : (∑ i ∈ range t, (f i - f (i+1))) ≤ ∑ i ∈ range t, event (p i) (p (i+1)) a := by
    exact sum_le_sum fun i _ => by simpa [event, f, abs_sub_comm] using le_abs_self (f i - f (i+1))
  have hpost' : (∑ i ∈ Ico t k, (f (i+1) - f i)) ≤ ∑ i ∈ Ico t k, event (p i) (p (i+1)) a := by
    exact sum_le_sum fun i _ => le_abs_self _
  rw [sum_range_sub'] at hpre'
  rw [sum_Ico_sub f ht] at hpost'
  have hpre : flag (homogeneous (p 0 a)) - flag (homogeneous (p t a)) ≤
      ∑ i ∈ range t, event (p i) (p (i+1)) a := hpre'
  have hpost : flag (homogeneous (p k a)) - flag (homogeneous (p t a)) ≤
      ∑ i ∈ Ico t k, event (p i) (p (i+1)) a := hpost'
  rw [h0, hm] at hpre
  rw [hk, hm] at hpost
  norm_num at hpre hpost
  rw [← sum_range_add_sum_Ico (fun i => event (p i) (p (i+1)) a) ht]
  linarith

theorem total_events {n k : ℕ} (hn : 2 ≤ n) {p : ℕ → PilePosition n} (run : pileRun n k p) :
    2 * (n : ℤ) ≤ ∑ t ∈ range k, ∑ a, event (p t) (p (t+1)) a := by
  rw [sum_comm]
  have h := Finset.sum_le_sum (s := (univ : Finset (Fin n))) (fun a _ => pile_event_total hn run a)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith

theorem move_total {n k : ℕ} {p : ℕ → PilePosition n} (run : pileRun n k p) :
    potential (p 0) - potential (p k) +
      2 * (∑ t ∈ range k, ∑ a, event (p t) (p (t+1)) a) ≤ (12 : ℤ) * k := by
  have h : ∀ t ∈ range k, potential (p t) - potential (p (t+1)) +
      2 * (∑ a, event (p t) (p (t+1)) a) ≤ (12 : ℤ) := by
    intro t ht
    have htk := mem_range.mp ht
    obtain ⟨m⟩ := moveData (run.2.2 t htk) (run_card_two run t (Nat.le_of_lt htk))
    exact m.cost
  have hs := Finset.sum_le_sum h
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hs
  rw [sum_range_sub'] at hs
  linarith

theorem winkler_lower_of_solvable {n k : ℕ} (hn : 2 ≤ n) (hsol : pileSolvable n k) :
    winklerBound n ≤ k := by
  obtain ⟨p, run⟩ := hsol
  have he := total_events hn run
  have hm := move_total run
  rw [run.1, run.2.1, potential_start, potential_goal] at hm
  have h : (n : ℤ) * (2*(n : ℤ)-1) ≤ 3*(k : ℤ) := by nlinarith
  have hn' : 1 ≤ 2*n := by omega
  have hnat : n * (2*n-1) ≤ 3*k := by
    exact_mod_cast (show (n : ℤ) * ((2*n-1 : ℕ) : ℤ) ≤ 3*(k : ℤ) by
      rw [Int.ofNat_sub hn']; push_cast; exact h)
  unfold winklerBound
  omega

end Winkler
