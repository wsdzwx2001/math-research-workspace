import Mathlib

open Finset

theorem anchors_hit_nonempty_rows {X : Type} [DecidableEq X]
    (R : Finset ℕ) (E : ℕ → Finset X) (z : ℕ) (hz : z ∈ R) (hzero : E z = ∅) :
    ∃ K : Finset X, K.card ≤ R.card - 1 ∧
      ∀ i ∈ R, E i ≠ ∅ → ¬ Disjoint K (E i) := by
  classical
  let J := R.filter (fun i => E i ≠ ∅)
  have ne (i : ℕ) (hi : i ∈ J) : (E i).Nonempty := by
    exact Finset.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hi).2
  let f : {i // i ∈ J} → X := fun i => (ne i.val i.property).choose
  let K := J.attach.image f
  have hsub : J ⊆ R.erase z := by
    intro i hi
    apply Finset.mem_erase.mpr
    constructor
    · intro heq
      subst i
      exact (Finset.mem_filter.mp hi).2 hzero
    · exact (Finset.mem_filter.mp hi).1
  refine ⟨K, ?_, ?_⟩
  · calc
      K.card ≤ J.attach.card := Finset.card_image_le
      _ = J.card := Finset.card_attach
      _ ≤ (R.erase z).card := Finset.card_le_card hsub
      _ = R.card - 1 := Finset.card_erase_of_mem hz
  · intro i hi hne
    have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨hi, hne⟩
    let y : {i // i ∈ J} := ⟨i, hiJ⟩
    have hx : f y ∈ E i := (ne i hiJ).choose_spec
    have hk : f y ∈ K := Finset.mem_image.mpr ⟨y, Finset.mem_attach J y, rfl⟩
    intro hd
    exact Finset.disjoint_left.mp hd hk hx

theorem anchors_force_perfect_first {X : Type} [DecidableEq X]
    (R : Finset ℕ) (E : ℕ → Finset X) (z : ℕ) (hz : z ∈ R) (hzero : E z = ∅) :
    ∃ K : Finset X, K.card ≤ R.card - 1 ∧
      ∃ i ∈ R, Disjoint K (E i) ∧
        (∀ j ∈ R, j < i → ¬ Disjoint K (E j)) ∧ E i = ∅ := by
  classical
  obtain ⟨K, hcard, hhit⟩ := anchors_hit_nonempty_rows R E z hz hzero
  let Z := R.filter (fun i => E i = ∅)
  have hZ : Z.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨hz, hzero⟩⟩
  let i := Z.min' hZ
  have hi : i ∈ Z := Finset.min'_mem Z hZ
  have hiR : i ∈ R := (Finset.mem_filter.mp hi).1
  have hiE : E i = ∅ := (Finset.mem_filter.mp hi).2
  refine ⟨K, hcard, i, hiR, ?_, ?_, hiE⟩
  · simp [hiE]
  · intro j hj hji
    apply hhit j hj
    intro hjzero
    have hjZ : j ∈ Z := Finset.mem_filter.mpr ⟨hj, hjzero⟩
    have hle : i ≤ j := Finset.min'_le Z j hjZ
    omega

/-- The constant one-vote distribution witnesses the exact win predicate used by the task. -/
theorem anchors_force_win {X : Type} [DecidableEq X]
    (R : Finset ℕ) (E : ℕ → Finset X) (z : ℕ) (hz : z ∈ R) (hzero : E z = ∅) :
    ∃ K : Finset X, K.card ≤ R.card - 1 ∧
      ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (U : I → Finset X) (r : I → ℕ),
        (∀ i, U i ⊆ K ∧ r i ∈ R ∧ Disjoint (U i) (E (r i)) ∧
          ∀ j ∈ R, j < r i → ¬ Disjoint (U i) (E j)) ∧
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
        ∀ x : X, (∑ i, if x ∈ E (r i) then w i else 0) ≤ (1 : ℝ) / 2 := by
  classical
  obtain ⟨K, hk, i, hi, hd, hearlier, hempty⟩ := anchors_force_perfect_first R E z hz hzero
  refine ⟨K, hk, PUnit, inferInstance, (fun _ => 1), (fun _ => K), (fun _ => i), ?_, ?_, ?_, ?_⟩
  · intro t
    exact ⟨Finset.Subset.rfl, hi, hd, hearlier⟩
  · intro t
    norm_num
  · simp
  · intro x
    simp [hempty]

theorem hard_budget_le_rows_minus_one {X : Type} [DecidableEq X]
    (R : Finset ℕ) (E : ℕ → Finset X) (z k : ℕ) (hz : z ∈ R) (hzero : E z = ∅)
    (hard : ∀ K : Finset X, K.card < k → ¬
      ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (U : I → Finset X) (r : I → ℕ),
        (∀ i, U i ⊆ K ∧ r i ∈ R ∧ Disjoint (U i) (E (r i)) ∧
          ∀ j ∈ R, j < r i → ¬ Disjoint (U i) (E j)) ∧
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
        ∀ x : X, (∑ i, if x ∈ E (r i) then w i else 0) ≤ (1 : ℝ) / 2) :
    k ≤ R.card - 1 := by
  obtain ⟨K, hk, hw⟩ := anchors_force_win R E z hz hzero
  by_contra! h
  exact (hard K (by omega)) hw

theorem double_log_witness_needs_seven (m k : ℕ) (hm : 2 ≤ m) (hk : k ≤ m - 1)
    (hgap : m ^ 2 < 2 ^ k) : 7 ≤ m := by
  by_contra! h
  have hm6 : m ≤ 6 := by omega
  have hp : (2 : ℕ)^k ≤ 2^(m-1) := Nat.pow_le_pow_right (by omega) hk
  have hsmall : ¬ m^2 < 2^(m-1) := by interval_cases m <;> norm_num
  exact hsmall (lt_of_lt_of_le hgap hp)
