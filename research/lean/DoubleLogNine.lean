import Mathlib

theorem rows_ge_nine_of_stronger_bound (m k : ℕ) (hm : 2 ≤ m)
    (hk : k ≤ max 1 (m - 2)) (hgap : m^2 < 2^k) : 9 ≤ m := by
  by_contra! h
  have hm8 : m ≤ 8 := by omega
  have hp : (2 : ℕ)^k ≤ 2^(max 1 (m-2)) := Nat.pow_le_pow_right (by omega) hk
  have hsmall : ¬ m^2 < 2^(max 1 (m-2)) := by interval_cases m <;> norm_num
  exact hsmall (lt_of_lt_of_le hgap hp)
