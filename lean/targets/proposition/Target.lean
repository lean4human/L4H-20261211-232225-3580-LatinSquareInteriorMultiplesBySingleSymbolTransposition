import Mathlib

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ k : ℕ, 2 ≤ k → k ≤ n - 3 →
    ∃ (π : Equiv.Perm (Fin n)) (a b : Fin n),
      let square (i c : Fin n) := Equiv.swap a b (π i + c)
      a < b ∧
        (∑ c : Fin n, ((Finset.range n).filter fun j =>
          ∃ h : j + 1 < n,
            square ⟨j, Nat.lt_trans (Nat.lt_succ_self j) h⟩ c <
              square ⟨j + 1, h⟩ c).card) = k * n
