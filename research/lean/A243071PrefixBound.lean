import Mathlib

/-- A geometric input lower bound and output upper bound constrain every visited prefix. -/
theorem prefix_growth_bound (p a n v d : ℕ)
    (hn : p * 7^d ≤ n) (hv : v + 1 ≤ (a + 1) * 2^d)
    (hvisit : n ≤ v) : p * 7^d + 1 ≤ (a + 1) * 2^d := by omega
