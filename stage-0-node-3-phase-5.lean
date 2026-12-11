import Mathlib

-- sudah diuji
import Mathlib.Data.Finset.Card
#check Finset.card_union_add_card_inter
--

-- [1] kategori: komutatif
-- tool: Menebak berdasarkan pola lalu di #check
-- query: Menebak dan kemudian di #check
-- hasil: Finset.inter_comm | posisi di hasil: pertama | jumlah percobaan: 1 kali
-- sumber nama: pola
#check Finset.inter_comm
example (s t : Finset ℕ) : s ∩ t = t ∩ s := by exact Finset.inter_comm s t

-- [2] kategori: asosiatif
-- tool: Menebak berdasarkan pola lalu di #check
-- query: Menebak dan kemudian di #check
-- hasil: Nat.gcd_assoc | posisi di hasil: pertama | jumlah percobaan: 1 kali
-- sumber nama: pola
#check Nat.gcd_assoc
example (a b c : ℕ) : Nat.gcd (Nat.gcd a b) c = Nat.gcd a (Nat.gcd b c) := by exact Nat.gcd_assoc a b c

-- [3] kategori: monoton
-- tool: exact?
-- query: by exact?
-- hasil: Real.sqrt_le_sqrt | posisi di hasil: pertama | jumlah percobaan: 1 kali
-- sumber nama: exact?
#check Monotone
#check Real.sqrt_le_sqrt
example (x y : ℝ) (h : x ≤ y) : Real.sqrt x ≤ Real.sqrt y := by exact Real.sqrt_le_sqrt h

-- [4] kategori: dvd
-- tool: loogle
-- query: ⊢ _ ∣ _ → _ ≤ _
-- hasil: Nat.le_of_dvd | posisi di hasil: pertama | jumlah percobaan: 1 kali
-- sumber nama: loogle
#check Nat.le_of_dvd
example (a b : ℕ) (hb : 0 < b) (h : a ∣ b) : a ≤ b := by exact Nat.le_of_dvd hb h

/-
s: {1, 2, 3}
s.powerset: {{}, {1}, {2}, {3}, {1, 2}, {1, 3}, {2, 3}, {1, 2, 3}}
-/
-- [5] kategori: kardinalitas
-- tool: loogle
-- query: Finset, ⊢ ?a.powerset.card = 2 ^ ?a.card
-- hasil: Finset.card_powerset | posisi di hasil: pertama | jumlah percobaan: 1 kali
-- sumber nama: loogle
example (s : Finset ℕ) : s.powerset.card = 2 ^ s.card := by exact Finset.card_powerset s

-- ujian ulang
-- [1'] kategori: komutatif
-- tool: exact?
-- query: by exact?
-- hasil: max_comm a b | posisi di hasil: pertama | jumlah percobaan: 1 kali
-- sumber nama: exact?
example (a b : ℝ) : max a b = max b a := by exact max_comm a b

-- [2'] kategori: asosiatif
-- tool: exact?
-- query: by exact?
-- hasil: min_assoc a b c | posisi di hasil: pertama | jumlah percobaan: 1 kali
-- sumber nama: exact?
example (a b c : ℝ) : min (min a b) c = min a (min b c) := by exact min_assoc a b c

-- tanpa instance
/-
example {α : Type*} (s t : Finset α) :
    (s ∪ t).card + (s ∩ t).card = s.card + t.card :=
  Finset.card_union_add_card_inter s t

failed to synthesize instance of type class
  DecidableEq α

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#check DecidableEq
/-
Finset melarang elemen ganda (nodup), operasi seperti gabungan (s ∪ t), irisan (s ∩ t), atau insert x s wajib memakai [DecidableEq α] agar Lean bisa memeriksa apakah elemen baru tersebut sudah ada di dalam himpunan atau belum.
-/
-- dengan instance
example {α : Type*} [DecidableEq α] (s t : Finset α) :
    (s ∪ t).card + (s ∩ t).card = s.card + t.card :=
  Finset.card_union_add_card_inter s t
-- C3
-- Finset.card_inter: (s ∩ t).card = s.card + t.card - (s ∪ t).card
example {α : Type*} [DecidableEq α] (s t : Finset α): (s ∩ t).card = s.card + t.card - (s ∪ t).card := by exact Finset.card_inter s t

-- Refleksi
-- tool exact? dipakai kalau mau cepet dan goalnya langsjng ketutup
-- tool loogle kalau goal nya belum ketutup sedang kita udah tahu polanya.
-- tool dokumentasi, cocok kalau mau nyari banyak lemma.