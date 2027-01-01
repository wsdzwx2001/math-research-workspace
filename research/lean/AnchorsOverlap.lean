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


theorem overlapping_rows_anchors {X : Type} [DecidableEq X]
    (R : Finset ℕ) (E : ℕ → Finset X) (z i j : ℕ) (x : X)
    (hz : z ∈ R) (hzero : E z = ∅) (hi : i ∈ R) (hj : j ∈ R)
    (hij : i ≠ j) (hxi : x ∈ E i) (hxj : x ∈ E j) :
    ∃ K : Finset X, K.card ≤ R.card - 2 ∧
      ∀ t ∈ R, E t ≠ ∅ → ¬ Disjoint K (E t) := by
  classical
  have hiz : i ≠ z := by intro h; subst i; simp [hzero] at hxi
  have hjz : j ≠ z := by intro h; subst j; simp [hzero] at hxj
  let A := (R.erase i).erase j
  have hzA : z ∈ A := by simp [A, hz, Ne.symm hiz, Ne.symm hjz]
  obtain ⟨K, hK, hhit⟩ := anchors_hit_nonempty_rows A E z hzA hzero
  refine ⟨insert x K, ?_, ?_⟩
  · have hj' : j ∈ R.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩
    have hcA : A.card = R.card - 2 := by
      simp [A, Finset.card_erase_of_mem hi, Finset.card_erase_of_mem hj']
      omega
    have hzcard : 0 < A.card := Finset.card_pos.mpr ⟨z, hzA⟩
    have hins : (insert x K).card ≤ K.card + 1 := Finset.card_insert_le _ _
    omega
  · intro t ht hne hd
    by_cases hti : t = i
    · subst t
      exact Finset.disjoint_left.mp hd (Finset.mem_insert_self x K) hxi
    by_cases htj : t = j
    · subst t
      exact Finset.disjoint_left.mp hd (Finset.mem_insert_self x K) hxj
    have htA : t ∈ A := by simp [A, ht, hti, htj]
    have hDK : Disjoint K (E t) := Finset.disjoint_of_subset_left (Finset.subset_insert x K) hd
    exact hhit t htA hne hDK


theorem disjoint_first_two_win {X : Type} [DecidableEq X]
    (R : Finset ℕ) (E : ℕ → Finset X) (i j : ℕ) (x : X)
    (hi : i ∈ R) (hj : j ∈ R) (hij : i < j)
    (hfirst : ∀ t ∈ R, t < i → False)
    (hsecond : ∀ t ∈ R, t < j → t = i)
    (hxi : x ∈ E i) (hdis : Disjoint (E i) (E j)) :
    ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (U : I → Finset X) (r : I → ℕ),
      (∀ t, U t ⊆ {x} ∧ r t ∈ R ∧ Disjoint (U t) (E (r t)) ∧
        ∀ l ∈ R, l < r t → ¬ Disjoint (U t) (E l)) ∧
      (∀ t, 0 ≤ w t) ∧ (∑ t, w t) = 1 ∧
      ∀ y : X, (∑ t, if y ∈ E (r t) then w t else 0) ≤ (1 : ℝ) / 2 := by
  classical
  let w : Fin 2 → ℝ := fun _ => 1/2
  let U : Fin 2 → Finset X := fun t => if t = 0 then ∅ else {x}
  let r : Fin 2 → ℕ := fun t => if t = 0 then i else j
  refine ⟨Fin 2, inferInstance, w, U, r, ?_, ?_, ?_, ?_⟩
  · intro t
    fin_cases t
    · change (∅ : Finset X) ⊆ {x} ∧ i ∈ R ∧ Disjoint (∅ : Finset X) (E i) ∧
        ∀ l ∈ R, l < i → ¬ Disjoint (∅ : Finset X) (E l)
      refine ⟨Finset.empty_subset _, hi, Finset.disjoint_empty_left _, ?_⟩
      intro l hl hli
      exact (hfirst l hl hli).elim
    · change ({x} : Finset X) ⊆ {x} ∧ j ∈ R ∧ Disjoint ({x} : Finset X) (E j) ∧
        ∀ l ∈ R, l < j → ¬ Disjoint ({x} : Finset X) (E l)
      have hxj : x ∉ E j := by intro h; exact Finset.disjoint_left.mp hdis hxi h
      refine ⟨Finset.Subset.rfl, hj, ?_, ?_⟩
      · simpa using hxj
      · intro l hl hlj
        have heq := hsecond l hl hlj
        subst l
        intro hd
        exact Finset.disjoint_left.mp hd (Finset.mem_singleton_self x) hxi
  · intro t
    norm_num [w]
  · simp [w, Fin.sum_univ_two]
  · intro y
    have hn : ¬ (y ∈ E i ∧ y ∈ E j) := by
      intro hh
      exact Finset.disjoint_left.mp hdis hh.1 hh.2
    by_cases h1 : y ∈ E i <;> by_cases h2 : y ∈ E j <;>
      simp [Fin.sum_univ_two, w, r, h1, h2] at * <;> norm_num at *


theorem hitting_set_forces_win {X : Type} [DecidableEq X]
    (R : Finset ℕ) (E : ℕ → Finset X) (z : ℕ) (hz : z ∈ R) (hzero : E z = ∅)
    (K : Finset X) (hhit : ∀ i ∈ R, E i ≠ ∅ → ¬ Disjoint K (E i)) :
    ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (U : I → Finset X) (r : I → ℕ),
      (∀ i, U i ⊆ K ∧ r i ∈ R ∧ Disjoint (U i) (E (r i)) ∧
        ∀ j ∈ R, j < r i → ¬ Disjoint (U i) (E j)) ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ x : X, (∑ i, if x ∈ E (r i) then w i else 0) ≤ (1 : ℝ) / 2 := by
  classical
  let Z := R.filter (fun i => E i = ∅)
  have hZ : Z.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨hz, hzero⟩⟩
  let i := Z.min' hZ
  have hi : i ∈ Z := Finset.min'_mem Z hZ
  have hiR : i ∈ R := (Finset.mem_filter.mp hi).1
  have hiE : E i = ∅ := (Finset.mem_filter.mp hi).2
  have hd : Disjoint K (E i) := by simp [hiE]
  have hearlier : ∀ j ∈ R, j < i → ¬ Disjoint K (E j) := by
    intro j hj hji
    apply hhit j hj
    intro hjzero
    have hjZ : j ∈ Z := Finset.mem_filter.mpr ⟨hj, hjzero⟩
    have hle : i ≤ j := Finset.min'_le Z j hjZ
    omega
  refine ⟨PUnit, inferInstance, (fun _ => 1), (fun _ => K), (fun _ => i), ?_, ?_, ?_, ?_⟩
  · intro t; exact ⟨Finset.Subset.rfl, hiR, hd, hearlier⟩
  · intro t; norm_num
  · simp
  · intro x; simp [hiE]

theorem two_less_anchor_win {X : Type} [DecidableEq X]
    (R : Finset ℕ) (E : ℕ → Finset X) (z : ℕ) (hz : z ∈ R) (hzero : E z = ∅)
    (hsize : 2 ≤ R.card) :
    ∃ K : Finset X, K.card ≤ max 1 (R.card - 2) ∧
      ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (U : I → Finset X) (r : I → ℕ),
        (∀ t, U t ⊆ K ∧ r t ∈ R ∧ Disjoint (U t) (E (r t)) ∧
          ∀ l ∈ R, l < r t → ¬ Disjoint (U t) (E l)) ∧
        (∀ t, 0 ≤ w t) ∧ (∑ t, w t) = 1 ∧
        ∀ y : X, (∑ t, if y ∈ E (r t) then w t else 0) ≤ (1 : ℝ) / 2 := by
  classical
  by_cases hover : ∃ i ∈ R, ∃ j ∈ R, i ≠ j ∧ ¬ Disjoint (E i) (E j)
  · obtain ⟨i, hi, j, hj, hij, hd⟩ := hover
    obtain ⟨x, hxi, hxj⟩ := Finset.not_disjoint_iff.mp hd
    obtain ⟨K, hk, hh⟩ := overlapping_rows_anchors R E z i j x hz hzero hi hj hij hxi hxj
    exact ⟨K, hk.trans (le_max_right _ _), hitting_set_forces_win R E z hz hzero K hh⟩
  · have hdis : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (E i) (E j) := by
      intro i hi j hj hij
      by_contra hd
      exact hover ⟨i, hi, j, hj, hij, hd⟩
    have hR : R.Nonempty := ⟨z, hz⟩
    let i := R.min' hR
    have hi : i ∈ R := Finset.min'_mem R hR
    have hfirst : ∀ t ∈ R, t < i → False := by
      intro t ht hti
      have htmin : i ≤ t := Finset.min'_le R t ht
      omega
    by_cases hiE : E i = ∅
    · refine ⟨∅, by simp, PUnit, inferInstance, (fun _ => 1), (fun _ => ∅), (fun _ => i), ?_, ?_, ?_, ?_⟩
      · intro t
        refine ⟨Finset.Subset.rfl, hi, Finset.disjoint_empty_left _, ?_⟩
        intro l hl hli
        exact (hfirst l hl hli).elim
      · intro t; norm_num
      · simp
      · intro y; simp [hiE]
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hiE
      have herase : (R.erase i).Nonempty := by
        apply Finset.card_pos.mp
        have hc := Finset.card_erase_of_mem hi
        omega
      let j := (R.erase i).min' herase
      have hjE : j ∈ R.erase i := Finset.min'_mem (R.erase i) herase
      have hj : j ∈ R := (Finset.mem_erase.mp hjE).2
      have hji : j ≠ i := (Finset.mem_erase.mp hjE).1
      have hij : i < j := by
        have hle : i ≤ j := Finset.min'_le R j hj
        omega
      have hsecond : ∀ t ∈ R, t < j → t = i := by
        intro t ht htj
        by_contra hti
        have hte : t ∈ R.erase i := Finset.mem_erase.mpr ⟨hti, ht⟩
        have hle : j ≤ t := Finset.min'_le (R.erase i) t hte
        omega
      obtain ⟨I, hI, w, U, r, hr, hw, hsum, herr⟩ :=
        disjoint_first_two_win R E i j x hi hj hij hfirst hsecond hx (hdis i hi j hj (Ne.symm hji))
      refine ⟨{x}, ?_, I, hI, w, U, r, hr, hw, hsum, herr⟩
      simp

theorem hard_budget_le_two_less {X : Type} [DecidableEq X]
    (R : Finset ℕ) (E : ℕ → Finset X) (z k : ℕ) (hz : z ∈ R) (hzero : E z = ∅)
    (hsize : 2 ≤ R.card)
    (hard : ∀ K : Finset X, K.card < k → ¬
      ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (U : I → Finset X) (r : I → ℕ),
        (∀ i, U i ⊆ K ∧ r i ∈ R ∧ Disjoint (U i) (E (r i)) ∧
          ∀ j ∈ R, j < r i → ¬ Disjoint (U i) (E j)) ∧
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
        ∀ x : X, (∑ i, if x ∈ E (r i) then w i else 0) ≤ (1 : ℝ) / 2) :
    k ≤ max 1 (R.card - 2) := by
  obtain ⟨K, hk, hw⟩ := two_less_anchor_win R E z hz hzero hsize
  by_contra! h
  exact (hard K (by omega)) hw

theorem witness_requires_nine_rows {X : Type} [DecidableEq X]
    (R : Finset ℕ) (E : ℕ → Finset X) (z k : ℕ) (hz : z ∈ R) (hzero : E z = ∅)
    (hsize : 2 ≤ R.card) (hgap : R.card ^ 2 < 2 ^ k)
    (hard : ∀ K : Finset X, K.card < k → ¬
      ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (U : I → Finset X) (r : I → ℕ),
        (∀ i, U i ⊆ K ∧ r i ∈ R ∧ Disjoint (U i) (E (r i)) ∧
          ∀ j ∈ R, j < r i → ¬ Disjoint (U i) (E j)) ∧
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
        ∀ x : X, (∑ i, if x ∈ E (r i) then w i else 0) ≤ (1 : ℝ) / 2) :
    9 ≤ R.card := by
  have hk := hard_budget_le_two_less R E z k hz hzero hsize hard
  have hp : (2 : ℕ)^k ≤ 2^(max 1 (R.card-2)) := Nat.pow_le_pow_right (by omega) hk
  by_contra! h
  have hm8 : R.card ≤ 8 := by omega
  have hsmall : ¬ R.card^2 < 2^(max 1 (R.card-2)) := by
    generalize heq : R.card = m at *
    interval_cases m <;> norm_num
  exact hsmall (lt_of_lt_of_le hgap hp)
