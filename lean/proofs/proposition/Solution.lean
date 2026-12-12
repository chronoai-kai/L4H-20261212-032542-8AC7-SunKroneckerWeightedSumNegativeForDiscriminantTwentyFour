import Target
import CheckedLarge
import VerifyCertificate

open scoped BigOperators

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro claim
  have hbound : (90601 : ℝ) ≤ (witness : ℝ) := by norm_num [witness]
  have h := claim (witness : ℝ) hbound
  rw [Nat.floor_natCast] at h
  change (∑ n ∈ Finset.Icc 1 witness,
    (-1 : ℤ) ^ (n + n.primeFactorsList.length) * chi24 n) < 0 at h
  have hI : Finset.Icc 1 witness = Finset.Ioc 0 witness := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hI] at h
  have heq : (∑ n ∈ Finset.Ioc 0 witness,
      (-1 : ℤ) ^ (n + n.primeFactorsList.length) * chi24 n) = - signedPrefix witness := by
    rw [signedPrefix, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun n hn =>
      chi24_target_term n (Finset.mem_Ioc.mp hn).1.ne')
  rw [heq, witness_sum (all_verified_of_intervals smallChecked largeChecked)] at h
  norm_num at h
