import Mathlib

open scoped BigOperators

def wishpool_target_prop : Prop :=
  let chi24 : ℕ → ℤ := fun n =>
    let r := n % 24
    if r = 1 ∨ r = 5 ∨ r = 19 ∨ r = 23 then 1
    else if r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 then -1
    else 0
  ∀ x : ℝ, 90601 ≤ x →
    (∑ n ∈ Finset.Icc 1 (Nat.floor x),
      (-1 : ℤ) ^ (n + n.primeFactorsList.length) * chi24 n) < 0
