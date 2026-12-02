import Mathlib

-- A. Baca nama → tebak pernyataan. Tulis prediksimu di komentar, lalu cocokkan.
#check lt_of_le_of_lt
#check Preorder
-- lt_of_le_of_lt.{u_1} {α : Type u_1} [Preorder α] {a b c : α} (hab : a ≤ b) (hbc : b < c) : a < c
#check Nat.le_of_dvd
-- Nat.le_of_dvd {m n : ℕ} (h : 0 < n) : m ∣ n → m ≤ n
#check add_pos
#check Type 1
#check AddZeroClass #check AddLeftStrictMono
#check Add
#check LT
-- add_pos.{u_1} {α : Type u_1} {a b c : α} [AddZeroClass α] [Preorder α] [AddLeftStrictMono α] (hbc : b < c) (ha : 0 < a) : b < c + a

#check mul_self_nonneg
-- mul_self_nonneg.{u} {R : Type u} [Semiring R] [LinearOrder R] [ExistsAddOfLE R] [PosMulMono R] [AddLeftMono R] (a : R) : 0 ≤ a * a
#check Nat.pos_of_ne_zero
-- Nat.pos_of_ne_zero {n : ℕ} : n ≠ 0 → 0 < n
#check Finset.card_union_le
-- Finset.card_union_le.{u_1} {α : Type u_1} [DecidableEq α] (s t : Finset α) : (s ∪ t).card ≤ s.card + t.card
#check Int.mul_pos
#check Int.sub_add_cancel
#check Nat.dvd_mul_right_of_dvd
#check Finset.inter_subset_left
#check Finset.inter_subset_right
#check Finset.card_le_card
#check neg_le_neg
#check abs_nonneg

-- B. Baca pernyataan → tebak nama. Ganti sorry dengan `exact <tebakanmu>`.
--    Salah nama? Pakai `exact?`, lalu catat pola yang meleset.

example (a b : ℤ) (h : 0 < a) (h' : 0 < b) : 0 < a * b := by exact mul_pos h h'

example (a b : ℤ) : a - b + b = a := by
  exact Int.sub_add_cancel a b

example (a b c : ℕ) (h : a ∣ b) : a ∣ b * c := by 
  exact Nat.dvd_mul_right_of_dvd h c

example (s t : Finset ℕ) : s ∩ t ⊆ s := by
  exact Finset.inter_subset_left

example (s t : Finset ℕ) (h : s ⊆ t) : s.card ≤ t.card := by exact Finset.card_le_card h

example (a b : ℤ) (h : a ≤ b) : -b ≤ -a := by
  exact neg_le_neg h

example (x : ℝ) : 0 ≤ |x| := by
  exact abs_nonneg x