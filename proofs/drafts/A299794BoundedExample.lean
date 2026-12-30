import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Tactic

namespace A299794BoundedExample

def Witness (n x y z w j k : ℕ) : Prop :=
  x ≥ y ∧ z ≤ w ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ^ 2 ∧
    (x = 4 ^ j ∨ 2 * y = 4 ^ j) ∧ x + 15 * y = 4 ^ k

theorem witnessAtEight : Witness 147463 65416 8 60580 117457 2 8 := by
  norm_num [Witness]

private theorem notSumTwoSquares {n p e : ℕ}
    (hn : n ≠ 0) (hp : p.Prime) (hp4 : p % 4 = 3) (hd : p ∣ n)
    (he : ¬ Even e) (hpow : p ^ e ∣ n) (hnext : ¬ p ^ (e + 1) ∣ n) :
    ¬ ∃ z w : ℕ, n = z ^ 2 + w ^ 2 := by
  intro h
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩
  have hval := (Nat.eq_sq_add_sq_iff.mp h) p hmem hp4
  rw [Nat.padicValNat_def, multiplicity_eq_of_dvd_of_not_dvd hpow hnext] at hval
  exact he hval

local macro "reject_with " p:num e:num : tactic =>
  `(tactic|
    apply notSumTwoSquares (p := $p) (e := $e) <;>
      (norm_num [Nat.dvd_iff_mod_eq_zero, Nat.even_iff] <;> contradiction))

set_option maxHeartbeats 2000000 in
theorem noWitnessBelowEight {x y z w j k : ℕ} (h : Witness 147463 x y z w j k) :
    8 ≤ k := by
  by_contra! hk
  obtain ⟨hxy, _, hs, hpow, hkpow⟩ := h
  have hpows : 4 ^ j ≤ 4 ^ k := by rcases hpow with h | h <;> omega
  have hj : j < 8 := lt_of_le_of_lt ((pow_le_pow_iff_right₀ (by decide : 1 < (4 : ℕ))).mp hpows) hk
  have hr : 147463 ^ 2 - x ^ 2 - y ^ 2 = z ^ 2 + w ^ 2 := by omega
  clear hs hpows
  rcases hpow with hx | hy
  · subst x
    have hy : y = (4 ^ k - 4 ^ j) / 15 := by omega
    subst y
    interval_cases k <;> interval_cases j <;> norm_num at hkpow <;>
      norm_num at hxy <;> norm_num at hr
    all_goals
      suffices hn : ¬ ∃ z w : ℕ, _ = z ^ 2 + w ^ 2 by exact hn ⟨z, w, hr⟩
      first
      | reject_with 3 1
      | reject_with 3 3
      | reject_with 7 1
      | reject_with 83 1
      | reject_with 127 1
      | reject_with 223 1
      | reject_with 1231 1
      | reject_with 60103 1
  · have hy' : y = 4 ^ j / 2 := by omega
    subst y
    have hx : x = 4 ^ k - 15 * (4 ^ j / 2) := by omega
    subst x
    interval_cases k <;> interval_cases j <;> norm_num at hy <;>
      norm_num at hkpow <;> norm_num at hxy <;> norm_num at hr
    all_goals
      suffices hn : ¬ ∃ z w : ℕ, _ = z ^ 2 + w ^ 2 by exact hn ⟨z, w, hr⟩
      first
      | reject_with 7 1
      | reject_with 11 1
      | reject_with 19 1
      | reject_with 47 1
      | reject_with 59 1
      | reject_with 67 1
      | reject_with 367 1
      | reject_with 647 1
      | reject_with 51511 1
      | reject_with 70451 1

#print axioms witnessAtEight
#print axioms noWitnessBelowEight

end A299794BoundedExample
