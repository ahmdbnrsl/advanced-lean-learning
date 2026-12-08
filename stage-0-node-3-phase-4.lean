import Mathlib

-- #1  query: Nat.Prime, ⊢ ?p ∣ ?a * ?b ↔ ?p ∣ ?a ∨ ?p ∣ ?b    tool: loogle  posisi: paling atas
#check Nat.Prime.dvd_mul
example (p a b : ℕ) (hp : p.Prime) : p ∣ a * b ↔ p ∣ a ∨ p ∣ b := by
  exact Nat.Prime.dvd_mul hp
-- #2 query: ⊢ 0 ≤ ?a ^ 2 tool: loogle posisi: ke empat
#check pow_two_nonneg
#check sq_nonneg
example (a : ℝ) : 0 ≤ a ^ 2 := by
  -- exact pow_two_nonneg a
  exact sq_nonneg a
-- #3 query: Finset.range, |- _ = (_ ^ _ - 1) / (_ - 1) tool: loogle posisi: kedua
#check geom_sum_eq
example (x : ℝ) (n : ℕ) (h : x ≠ 1) : ∑ i ∈ Finset.range n, x ^ i = (x ^ n - 1) / (x - 1) := by
  exact geom_sum_eq h n
-- #4 query: by exact? tool: exact? posisi: paling atas
#check deriv_fun_mul
#check DifferentiableAt
example (f g : ℝ → ℝ) (x : ℝ)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    deriv (fun y => f y * g y) x = deriv f x * g x + f x * deriv g x := by
  exact deriv_fun_mul hf hg
-- #5 query: by exact? tool: exact? posisi: paling atas
#check Finset.sum_range_id_mul_two
example (n : ℕ) : (∑ i ∈ Finset.range n, i) * 2 = n * (n - 1) := by exact Finset.sum_range_id_mul_two n
