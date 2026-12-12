import Convolution

open scoped BigOperators

def coprimeSixPrefix (n : ℕ) : ℕ :=
  2 * (n / 6) + (if 1 ≤ n % 6 then 1 else 0) + (if 5 ≤ n % 6 then 1 else 0)

theorem chi24_sq (k : ℕ) : chi24 (k ^ 2) = if k % 6 = 1 ∨ k % 6 = 5 then 1 else 0 := by
  have table : ∀ r : Fin 24, chi24 (r.val ^ 2) =
      if r.val % 6 = 1 ∨ r.val % 6 = 5 then 1 else 0 := by decide +kernel
  have h := table ⟨k % 24, Nat.mod_lt _ (by decide)⟩
  change chi24 ((k % 24) ^ 2) =
    (if (k % 24) % 6 = 1 ∨ (k % 24) % 6 = 5 then 1 else 0) at h
  rw [pow_two, chi24_mul, chi24_reduce, ← chi24_mul, ← pow_two,
    Nat.mod_mod_of_dvd k (show 6 ∣ 24 by decide)] at h
  exact h

theorem coprimeSixPrefix_succ (n : ℕ) :
    (coprimeSixPrefix (n + 1) : ℤ) = (coprimeSixPrefix n : ℤ) + chi24 ((n + 1) ^ 2) := by
  rw [chi24_sq]
  unfold coprimeSixPrefix
  split_ifs <;> omega

theorem coprimeSixPrefix_sum (n : ℕ) : (coprimeSixPrefix n : ℤ) =
    ∑ k ∈ Finset.Ioc 0 n, chi24 (k ^ 2) := by
  induction n with
  | zero => simp [coprimeSixPrefix]
  | succ n ih =>
    rw [coprimeSixPrefix_succ, ih, Finset.sum_Ioc_succ_top (Nat.zero_le n)]

theorem twistedSquares_sum (n : ℕ) :
    (∑ k ∈ Finset.Ioc 0 n, squareIndicator k * chi24 k) = (coprimeSixPrefix n.sqrt : ℤ) := by
  classical
  rw [coprimeSixPrefix_sum]
  have hset : (Finset.Ioc 0 n).filter IsSquare =
      (Finset.Ioc 0 n.sqrt).image (fun k => k ^ 2) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hm0, hmn⟩, k, rfl⟩
      refine ⟨k, ⟨Nat.pos_of_ne_zero (fun h => by simp [h] at hm0), ?_⟩, by ring⟩
      exact Nat.le_sqrt.mpr hmn
    · rintro ⟨k, ⟨hk0, hkn⟩, rfl⟩
      exact ⟨⟨pow_pos hk0 _, Nat.le_sqrt'.mp hkn⟩, k, pow_two k⟩
  calc
    _ = ∑ k ∈ Finset.Ioc 0 n with IsSquare k, chi24 k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 := (Finset.mem_Ioc.mp hk).1.ne'
      by_cases hs : IsSquare k <;> simp [squareIndicator, hk0, hs]
    _ = _ := by
      rw [hset, Finset.sum_image (Nat.pow_left_injective (by decide : 2 ≠ 0)).injOn]
