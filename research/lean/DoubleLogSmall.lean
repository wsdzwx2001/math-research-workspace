import Mathlib

theorem no_double_log_gap_small_row_count (m : ℕ) (hlo : 2 ≤ m) (hhi : m ≤ 6) :
    ¬ m^2 < 2^(m-1) := by
  interval_cases m <;> norm_num
