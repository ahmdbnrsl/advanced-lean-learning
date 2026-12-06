import Mathlib

example (a b c : ℕ) (h : a ∣ b) : a ∣ b * c := by exact Nat.dvd_mul_right_of_dvd h c
example (a b : ℤ) (h : a ≤ b) : -b ≤ -a := by exact Int.neg_le_neg h
example (a b c : ℕ) : a * b * c = a * (b * c) := by exact Nat.mul_assoc a b c
example (s t : Finset ℕ) (h : s ⊆ t) : s.card ≤ t.card := by exact Finset.card_le_card h

/-
Resume Fase 3, Loogle: Loogle mencari lemma berdasarkan bentuk pernyataannya,
tanpa perlu goal, sehingga cocok dipakai ketika polanya sudah diketahui tetapi
namanya terlupa; `exact?` sebaliknya membutuhkan goal dan hanya menutupnya
langsung dengan satu lemma. Query bisa berupa konstanta (`Finset.card`),
potongan nama dalam tanda kutip (`"card_union"`), pola (`Finset.card (_ ∪ _)`),
atau konklusi saja dengan `|-`, dan beberapa filter dipisah koma sehingga hasil
harus memenuhi semuanya. `_` adalah wildcard yang independen di setiap
kemunculannya, sedangkan `?a` dengan nama yang sama mengikat semua
kemunculannya ke term yang sama, sehingga `?a * ?b * ?c = ?a * (?b * ?c)` lebih
presisi daripada versi `_`. Hasil yang terlalu banyak atau tidak relevan
(misalnya query kardinalitas yang menghasilkan lemma polinomial) hampir selalu
berarti pola terlalu longgar, dan solusinya adalah menambah konstanta, filter,
atau metavariabel pengikat. Pola yang cocok bisa menghasilkan beberapa kandidat
(misalnya `dvd_mul_left_of_dvd` dan `dvd_mul_right_of_dvd`), jadi pilihan akhir
ditentukan oleh bentuk goal, dan lemma yang ditemukan selalu diverifikasi dengan
`#check` di luar blok `by`. Versi `Nat.`/`Int.` adalah turunan khusus tipe dari
lemma generik di root namespace, dan `#loogle` memerlukan akses jaringan sehingga
di live.lean-lang.org dipakai antarmuka web loogle.lean-lang.org.
Hitungan kueri (Loogle web, 6 Des 2026): Finset.card → 1775; "card_union" → 19;
Finset.card (_ ∪ _) → 41; Finset.card (_ ∪ _), _ ≤ _ + _ → 1 (Finset.card_union_le).
-/