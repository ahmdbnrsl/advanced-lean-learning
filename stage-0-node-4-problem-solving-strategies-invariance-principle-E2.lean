import Mathlib

inductive Step : Multiset ℕ → Multiset ℕ → Prop
  | move (a b : ℕ) (s : Multiset ℕ) (h : b ≤ a) :
      Step (a ::ₘ b ::ₘ s) ((a - b) ::ₘ s)

theorem step_parity {s₁ s₂ : Multiset ℕ} (h : Step s₁ s₂) :
    s₂.sum % 2 = s₁.sum % 2 := by
  cases h with
  | move a b s hle =>
    simp only [Multiset.sum_cons]
    omega

theorem steps_parity {s₁ s₂ : Multiset ℕ}
    (h : Relation.ReflTransGen Step s₁ s₂) :
    s₂.sum % 2 = s₁.sum % 2 := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    rw [step_parity hstep, ih]

def initBoard : ℕ → Multiset ℕ
  | 0 => 0
  | n + 1 => (2 * n + 1) ::ₘ (2 * n + 2) ::ₘ initBoard n

theorem initBoard_sum (n : ℕ) : (initBoard n).sum = n * (2 * n + 1) := by
  induction n with
  | zero => simp [initBoard]
  | succ n ih =>
    simp [initBoard, ih]
    ring

theorem engel_E2 (n x : ℕ) (hn : n % 2 = 1)
    (h : Relation.ReflTransGen Step (initBoard n) {x}) :
    x % 2 = 1 := by
  have hpar := steps_parity h
  simp [initBoard_sum] at hpar
  rw [hpar, Nat.mul_mod, hn]
  omega
