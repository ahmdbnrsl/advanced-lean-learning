import Mathlib

-- 1. Sudah tahu namanya: lihat tipenya
#check mul_comm
#check Nat.add_assoc
#check Nat.add_comm
#check Nat.dvd_trans

example (a b c : ℕ) : a * (b + c) = a * b + a * c := by
  #check Nat.mul_add a b c
  exact Nat.mul_add a b c

-- 2. exact? : cari lemma yang langsung menutup goal
example (a b : ℕ) : a * b = b * a := by
  -- exact?
  exact Nat.mul_comm a b

-- 3. apply? : cari lemma yang memajukan goal
example (a b c : ℕ) (h₁ : a ∣ b) (h₂ : b ∣ c) : a ∣ c := by
  -- apply?
  exact Nat.dvd_trans h₁ h₂

-- 4. rw? : cari persamaan atau iff untuk menulis ulang goal
example (s t : List ℕ) : (s ++ t).length = t.length + s.length := by
  -- rw?
  rw [List.length_append]
  exact Nat.add_comm s.length t.length

-- A
#check Int.add_le_add_iff_right
example (a b c : ℤ) (h : a ≤ b) : a + c ≤ b + c := by
  exact (Int.add_le_add_iff_right c).mpr h

-- B
#check Nat.dvd_mul_right
example (n : ℕ) : n ∣ n * 7 := by
  exact Nat.dvd_mul_right n 7

-- C
#check Nat.Prime
#check Nat.Prime.two_le
example (p : ℕ) (hp : p.Prime) : 2 ≤ p := by
  exact Nat.Prime.two_le hp

-- D (agak tricky)
#check Finset
#check Finset ℕ
#check Finset.card_union_add_card_inter
#check DecidableEq
#check Sort
example (s t : Finset ℕ) :
    (s ∪ t).card + (s ∩ t).card = s.card + t.card := by
  #check (s ∪ t).card
  rw [Finset.card_union_add_card_inter]
