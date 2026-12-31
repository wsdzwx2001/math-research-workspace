import Mathlib

namespace A243071RankCode

noncomputable def primeAt (r : ℕ) : ℕ := Nat.nth Nat.Prime r

noncomputable def predecessor (p : ℕ) : ℕ :=
  if p = 2 then 1 else primeAt (Nat.count Nat.Prime p - 1)

noncomputable def shiftDown (n : ℕ) : ℕ :=
  n.factorization.prod fun p e => predecessor p ^ e

noncomputable def denote (ranks : List ℕ) : ℕ := (ranks.map primeAt).prod

def weight : List ℕ → ℕ
  | [] => 0
  | r :: rs => 2 ^ r + 2 * weight rs

def maxRank : List ℕ → ℕ
  | [] => 0
  | r :: rs => max r (maxRank rs)

def height (rs : List ℕ) : ℕ := maxRank rs + rs.length

theorem shiftDown_eq_frozen (n : ℕ) :
    shiftDown n = n.factorization.prod (fun p e =>
      if p = 2 then 1 else (Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1)) ^ e) := by
  unfold shiftDown Finsupp.prod
  apply Finset.prod_congr rfl
  intro p _
  by_cases hp : p = 2 <;> simp [predecessor, primeAt, hp]

theorem denote_cons (r : ℕ) (rs : List ℕ) : denote (r :: rs) = primeAt r * denote rs := by
  simp [denote]

theorem denote_pos (rs : List ℕ) : 0 < denote rs := by
  induction rs with
  | nil => decide
  | cons r rs ih => exact (denote_cons r rs).symm ▸ mul_pos (Nat.prime_nth_prime r).pos ih

theorem two_le_denote {rs : List ℕ} (hne : rs ≠ []) : 2 ≤ denote rs := by
  cases rs with
  | nil => contradiction
  | cons r rs =>
    rw [denote_cons]
    have h : 2 ≤ primeAt r := (Nat.prime_nth_prime r).two_le
    have hpos := denote_pos rs
    nlinarith [Nat.mul_le_mul_left (primeAt r) (show 1 ≤ denote rs by omega)]

theorem shiftDown_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    shiftDown (m * n) = shiftDown m * shiftDown n := by
  unfold shiftDown
  rw [Nat.factorization_mul hm hn, Finsupp.prod_add_index]
  · simp
  · intros
    rw [pow_add]

theorem shiftDown_prime_succ (r : ℕ) :
    shiftDown (primeAt (r + 1)) = primeAt r := by
  have hp : (primeAt (r + 1)).Prime := Nat.prime_nth_prime _
  have hc : Nat.count Nat.Prime (primeAt (r + 1)) = r + 1 :=
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _
  have hne : primeAt (r + 1) ≠ 2 := by
    have h := Nat.add_two_le_nth_prime (r + 1)
    change r + 1 + 2 ≤ primeAt (r + 1) at h
    omega
  rw [shiftDown, hp.factorization, Finsupp.prod_single_index]
  · simp [predecessor, hc, hne]
  · simp

theorem denote_odd {rs : List ℕ} (hp : ∀ r ∈ rs, 0 < r) : Odd (denote rs) := by
  induction rs with
  | nil => exact ⟨0, rfl⟩
  | cons r rs ih =>
    have hr := hp r (by simp)
    have hne : primeAt r ≠ 2 := by
      have h := Nat.add_two_le_nth_prime r
      change r + 2 ≤ primeAt r at h
      omega
    rw [denote_cons]
    exact (Nat.prime_nth_prime r).odd_of_ne_two hne |>.mul (ih fun q hq => hp q (by simp [hq]))

theorem shiftDown_denote_pos {rs : List ℕ} (hp : ∀ r ∈ rs, 0 < r) :
    shiftDown (denote rs) = denote (rs.map Nat.pred) := by
  induction rs with
  | nil => simp [denote, shiftDown]
  | cons r rs ih =>
    have hr := hp r (by simp)
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    have htail := ih (fun q hq => hp q (by simp [hq]))
    simp only [List.map_cons, denote_cons, Nat.pred_succ]
    have hne : primeAt (t + 1) ≠ 0 := (Nat.prime_nth_prime _).ne_zero
    rw [shiftDown_mul hne (denote_pos rs).ne',
      shiftDown_prime_succ, htail]

theorem weight_pred {rs : List ℕ} (hp : ∀ r ∈ rs, 0 < r) :
    weight rs = 2 * weight (rs.map Nat.pred) := by
  induction rs with
  | nil => simp [weight]
  | cons r rs ih =>
    have hr := hp r (by simp)
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    have htail := ih (fun q hq => hp q (by simp [hq]))
    simp only [List.map_cons, Nat.pred_succ, weight, pow_succ]
    rw [htail]
    ring

theorem maxRank_pred (rs : List ℕ) : maxRank (rs.map Nat.pred) = (maxRank rs).pred := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, maxRank, ih]
    rcases le_total r (maxRank rs) with h | h
    · rw [max_eq_right h, max_eq_right (Nat.pred_le_pred h)]
    · rw [max_eq_left h, max_eq_left (Nat.pred_le_pred h)]

theorem height_zero_cons (rs : List ℕ) : height (0 :: rs) = height rs + 1 := by
  simp [height, maxRank, Nat.add_assoc]

theorem height_pred_cons {r : ℕ} {rs : List ℕ} (hr : 0 < r) :
    height ((r :: rs).map Nat.pred) + 1 = height (r :: rs) := by
  have hm : 0 < maxRank (r :: rs) := by
    simp only [maxRank]
    omega
  simp only [height, maxRank_pred, List.length_map, Nat.pred_eq_sub_one]
  omega

theorem rank_identity (a : ℕ → ℕ) (h₂ : a 2 = 1)
    (hEven : ∀ n, 2 ≤ n → a (2 * n) = 2 * a n)
    (hOdd : ∀ n, 1 ≤ n → a (2 * n + 1) = 1 + 2 * a (shiftDown (2 * n + 1)))
    (rs : List ℕ) (hs : rs.Pairwise (· ≤ ·)) (hne : rs ≠ []) :
    a (denote rs) + 1 + weight rs = 3 * 2 ^ (height rs - 1) := by
  suffices ∀ m (rs : List ℕ), height rs = m → rs.Pairwise (· ≤ ·) → rs ≠ [] →
      a (denote rs) + 1 + weight rs = 3 * 2 ^ (height rs - 1) from
    this _ rs rfl hs hne
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro rs hm hs hne
    cases rs with
    | nil => contradiction
    | cons r rs =>
      by_cases hr : r = 0
      · subst r
        cases rs with
        | nil => norm_num [denote, primeAt, h₂, weight, height, maxRank]
        | cons q qs =>
          have hlt : height (q :: qs) < m := by rw [← hm, height_zero_cons]; omega
          have htail := ih _ hlt (q :: qs) rfl (List.pairwise_cons.mp hs).2 (by simp)
          have hp : 0 < height (q :: qs) := by simp [height]
          have hden := two_le_denote (rs := q :: qs) (by simp)
          rw [height_zero_cons,
            show height (q :: qs) + 1 - 1 = (height (q :: qs) - 1) + 1 by omega,
            pow_succ, denote_cons, show primeAt 0 = 2 from Nat.nth_prime_zero_eq_two,
            hEven _ hden]
          change 2 * a (denote (q :: qs)) + 1 + (1 + 2 * weight (q :: qs)) =
            3 * (2 ^ (height (q :: qs) - 1) * 2)
          omega
      · have hr' : 0 < r := Nat.pos_of_ne_zero hr
        have hp : ∀ x ∈ r :: rs, 0 < x := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hr'
          · exact hr'.trans_le ((List.pairwise_cons.mp hs).1 _ hx)
        let down := (r :: rs).map Nat.pred
        have hDownPair : down.Pairwise (· ≤ ·) := by
          dsimp [down]
          rw [List.pairwise_map]
          exact hs.imp (fun h => Nat.pred_le_pred h)
        have hd : height down + 1 = height (r :: rs) := height_pred_cons hr'
        have hlt : height down < m := by omega
        have hDown := ih _ hlt down rfl hDownPair (by simp [down])
        have hdpos : 0 < height down := by simp [down, height]
        have hon := denote_odd hp
        obtain ⟨m, hm⟩ := hon
        have hden := two_le_denote (rs := r :: rs) (by simp)
        have hm' : denote (r :: rs) = 2 * m + 1 := by omega
        have hStep := hOdd m (by omega)
        rw [← hm', shiftDown_denote_pos hp] at hStep
        change a (denote (r :: rs)) = 1 + 2 * a (denote down) at hStep
        have hWeight : weight (r :: rs) = 2 * weight down := weight_pred hp
        rw [hStep, hWeight, ← hd, show height down + 1 - 1 = (height down - 1) + 1 by omega, pow_succ]
        omega

def factorRanks (n : ℕ) : List ℕ := n.primeFactorsList.map (Nat.count Nat.Prime)

theorem factorRanks_sorted (n : ℕ) : (factorRanks n).Pairwise (· ≤ ·) := by
  rw [factorRanks, List.pairwise_map]
  exact (Nat.primeFactorsList_sorted n).pairwise.imp (fun h => Nat.count_monotone _ h)

theorem denote_factorRanks {n : ℕ} (hn : n ≠ 0) : denote (factorRanks n) = n := by
  calc
    denote (factorRanks n) = n.primeFactorsList.prod := by
      unfold denote factorRanks
      rw [List.map_map]
      congr 1
      nth_rw 2 [← List.map_id n.primeFactorsList]
      apply List.map_congr_left
      intro p hp
      exact Nat.nth_count (Nat.prime_of_mem_primeFactorsList hp)
    _ = n := Nat.prod_primeFactorsList hn

theorem rank_identity_frozen (a : ℕ → ℕ) (h₂ : a 2 = 1)
    (hEven : ∀ n, 2 ≤ n → a (2 * n) = 2 * a n)
    (hOdd : ∀ n, 1 ≤ n → a (2*n+1) = 1 + 2 * a ((2*n+1).factorization.prod (fun p e =>
      if p = 2 then 1 else (Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1)) ^ e)))
    (n : ℕ) (hn : 2 ≤ n) :
    a n + 1 + weight (factorRanks n) = 3 * 2 ^ (height (factorRanks n) - 1) := by
  have hd := denote_factorRanks (n := n) (by omega)
  have hne : factorRanks n ≠ [] := by
    intro hempty
    rw [hempty] at hd
    change 1 = n at hd
    omega
  simpa only [hd] using rank_identity a h₂ hEven
    (fun m hm => by simpa only [shiftDown_eq_frozen] using hOdd m hm)
    (factorRanks n) (factorRanks_sorted n) hne
theorem weight_append_single (rs : List ℕ) (l : ℕ) :
    weight (rs ++ [l]) = weight rs + 2 ^ (l + rs.length) := by
  induction rs with
  | nil => simp [weight]
  | cons r rs ih =>
    simp only [List.cons_append, weight, ih, List.length_cons, ← Nat.add_assoc, pow_succ]
    ring

theorem maxRank_append_single {rs : List ℕ} {l : ℕ} (hb : ∀ r ∈ rs, r ≤ l) :
    maxRank (rs ++ [l]) = l := by
  induction rs with
  | nil => simp [maxRank]
  | cons r rs ih =>
    have hr := hb r (by simp)
    simp only [List.cons_append, maxRank, ih (fun q hq => hb q (by simp [hq])), max_eq_right hr]

theorem fixed_iff_rank_equation (a : ℕ → ℕ) (h₂ : a 2 = 1)
    (hEven : ∀ n, 2 ≤ n → a (2 * n) = 2 * a n)
    (hOdd : ∀ n, 1 ≤ n → a (2 * n + 1) = 1 + 2 * a (shiftDown (2 * n + 1)))
    (rs : List ℕ) (l : ℕ) (hs : (rs ++ [l]).Pairwise (· ≤ ·)) :
    a (denote (rs ++ [l])) = denote (rs ++ [l]) ↔
      denote (rs ++ [l]) + weight rs + 1 = 2 ^ (l + rs.length + 1) := by
  have hb : ∀ r ∈ rs, r ≤ l := by
    intro r hr
    exact (List.pairwise_append.mp hs).2.2 r hr l (by simp)
  have h := rank_identity a h₂ hEven hOdd (rs ++ [l]) hs (by simp)
  rw [weight_append_single, height, maxRank_append_single hb, List.length_append] at h
  simp only [List.length_singleton, Nat.add_assoc] at h
  rw [show l + (rs.length + 1) - 1 = l + rs.length by omega] at h
  rw [pow_succ]
  omega
theorem weight_append (rs ts : List ℕ) :
    weight (rs ++ ts) = weight rs + 2 ^ rs.length * weight ts := by
  induction rs with
  | nil => simp [weight]
  | cons r rs ih =>
    simp only [List.cons_append, weight, ih, List.length_cons, pow_succ]
    ring

theorem maxRank_append (rs ts : List ℕ) :
    maxRank (rs ++ ts) = max (maxRank rs) (maxRank ts) := by
  induction rs with
  | nil => simp [maxRank]
  | cons r rs ih => simp only [List.cons_append, maxRank, ih, max_assoc]

theorem le_maxRank_of_mem {r : ℕ} {rs : List ℕ} (hr : r ∈ rs) : r ≤ maxRank rs := by
  induction rs with
  | nil => simp at hr
  | cons q rs ih =>
    rcases List.mem_cons.mp hr with rfl | hr
    · exact le_max_left _ _
    · exact (ih hr).trans (le_max_right _ _)

theorem weight_succ_bound {r : ℕ} {rs : List ℕ} (hb : ∀ q ∈ rs, q ≤ r) :
    weight rs + 2 ^ r ≤ 2 ^ (r + rs.length) := by
  induction rs with
  | nil => simp [weight]
  | cons q rs ih =>
    have hq : (2 : ℕ) ^ q ≤ 2 ^ r := pow_le_pow_right₀ (by decide) (hb q (by simp))
    have htail := ih (fun t ht => hb t (by simp [ht]))
    simp only [weight, List.length_cons, ← Nat.add_assoc, pow_succ]
    omega

theorem insert_existing_rank_bound (a : ℕ → ℕ) (h₂ : a 2 = 1)
    (hEven : ∀ n, 2 ≤ n → a (2 * n) = 2 * a n)
    (hOdd : ∀ n, 1 ≤ n → a (2 * n + 1) = 1 + 2 * a (shiftDown (2 * n + 1)))
    (before after : List ℕ) (r : ℕ) (hm : r ∈ before ++ after)
    (hs : (before ++ after).Pairwise (· ≤ ·))
    (hs' : (before ++ r :: after).Pairwise (· ≤ ·)) :
    a (denote (before ++ r :: after)) + (2 ^ r - 1) ≤ 2 * a (denote (before ++ after)) := by
  have hne : before ++ after ≠ [] := by
    intro he
    rw [he] at hm
    simp at hm
  have hbefore : ∀ q ∈ before, q ≤ r :=
    fun q hq => (List.pairwise_append.mp hs').2.2 q hq r (by simp)
  have hMax := le_maxRank_of_mem hm
  have hHeight : height (before ++ r :: after) = height (before ++ after) + 1 := by
    simp only [maxRank_append] at hMax
    simp only [height, maxRank_append, maxRank, List.length_append, List.length_cons]
    omega
  have hPositive : 0 < height (before ++ after) := by
    have hh := List.length_pos_iff.mpr hne
    simp only [height]
    omega
  have hOld := rank_identity a h₂ hEven hOdd (before ++ after) hs hne
  have hNew := rank_identity a h₂ hEven hOdd (before ++ r :: after) hs' (by simp)
  rw [hHeight,
    show height (before ++ after) + 1 - 1 = (height (before ++ after) - 1) + 1 by omega,
    pow_succ] at hNew
  have hWeight : weight (before ++ r :: after) + weight before =
      2 * weight (before ++ after) + 2 ^ (r + before.length) := by
    rw [weight_append, weight_append, weight, pow_add]
    ring
  have hb := weight_succ_bound hbefore
  have hpow : 0 < (2 : ℕ) ^ r := by positivity
  omega
theorem rank_value_bounds (a : ℕ → ℕ) (h₂ : a 2 = 1)
    (hEven : ∀ n, 2 ≤ n → a (2 * n) = 2 * a n)
    (hOdd : ∀ n, 1 ≤ n → a (2 * n + 1) = 1 + 2 * a (shiftDown (2 * n + 1)))
    (rs : List ℕ) (l : ℕ) (hs : (rs ++ [l]).Pairwise (· ≤ ·)) :
    2 ^ (l + rs.length) + 2 ^ l ≤ a (denote (rs ++ [l])) + 1 ∧
      a (denote (rs ++ [l])) + 1 ≤ 2 ^ (l + rs.length + 1) := by
  have hb : ∀ r ∈ rs, r ≤ l :=
    fun r hr => (List.pairwise_append.mp hs).2.2 r hr l (by simp)
  have hw := weight_succ_bound hb
  have h := rank_identity a h₂ hEven hOdd (rs ++ [l]) hs (by simp)
  rw [weight_append_single, height, maxRank_append_single hb, List.length_append] at h
  simp only [List.length_singleton, Nat.add_assoc] at h
  rw [show l + (rs.length + 1) - 1 = l + rs.length by omega] at h
  rw [pow_succ]
  omega
theorem prepend_lower_rank (a : ℕ → ℕ) (h₂ : a 2 = 1)
    (hEven : ∀ n, 2 ≤ n → a (2 * n) = 2 * a n)
    (hOdd : ∀ n, 1 ≤ n → a (2 * n + 1) = 1 + 2 * a (shiftDown (2 * n + 1)))
    (r : ℕ) (rs : List ℕ) (hne : rs ≠ []) (hs : (r :: rs).Pairwise (· ≤ ·)) :
    a (primeAt r * denote rs) + 2 ^ r = 2 * a (denote rs) + 1 := by
  have htail := (List.pairwise_cons.mp hs).2
  have hmax : r ≤ maxRank rs := by
    cases rs with
    | nil => contradiction
    | cons q qs =>
      exact ((List.pairwise_cons.mp hs).1 q (by simp)).trans
        (le_maxRank_of_mem (by simp))
  have hHeight : height (r :: rs) = height rs + 1 := by
    simp only [height, maxRank, max_eq_right hmax, List.length_cons, Nat.add_assoc]
  have hpos : 0 < height rs := by
    have := List.length_pos_iff.mpr hne
    simp only [height]
    omega
  have hold := rank_identity a h₂ hEven hOdd rs htail hne
  have hnew := rank_identity a h₂ hEven hOdd (r :: rs) hs (by simp)
  rw [hHeight, show height rs + 1 - 1 = (height rs - 1) + 1 by omega,
    pow_succ, weight, denote_cons] at hnew
  omega

theorem prepend_odd_rank_stays_below (a : ℕ → ℕ) (h₂ : a 2 = 1)
    (hEven : ∀ n, 2 ≤ n → a (2 * n) = 2 * a n)
    (hOdd : ∀ n, 1 ≤ n → a (2 * n + 1) = 1 + 2 * a (shiftDown (2 * n + 1)))
    (r : ℕ) (rs : List ℕ) (hne : rs ≠ []) (hs : (r :: rs).Pairwise (· ≤ ·))
    (hr : 0 < r) (ha : a (denote rs) ≤ denote rs) :
    a (primeAt r * denote rs) < primeAt r * denote rs := by
  have v := prepend_lower_rank a h₂ hEven hOdd r rs hne hs
  have hPrime : 3 ≤ primeAt r := by
    have h := Nat.add_two_le_nth_prime r
    change r + 2 ≤ primeAt r at h
    omega
  have hDenote := two_le_denote hne
  have hMul := Nat.mul_le_mul_right (denote rs) hPrime
  have hp : 0 < (2 : ℕ) ^ r := by positivity
  omega
theorem prepend_lower_rank_block (a : ℕ → ℕ) (h₂ : a 2 = 1)
    (hEven : ∀ n, 2 ≤ n → a (2 * n) = 2 * a n)
    (hOdd : ∀ n, 1 ≤ n → a (2 * n + 1) = 1 + 2 * a (shiftDown (2 * n + 1)))
    (r : ℕ) (rs : List ℕ) (hne : rs ≠ []) (hs : rs.Pairwise (· ≤ ·))
    (hb : ∀ q ∈ rs, r ≤ q) (e : ℕ) :
    a (denote (List.replicate e r ++ rs)) + 2 ^ e * (2 ^ r - 1) =
      2 ^ e * a (denote rs) + (2 ^ r - 1) := by
  have hSorted (k : ℕ) : (List.replicate k r ++ rs).Pairwise (· ≤ ·) := by
    induction k with
    | zero => simpa using hs
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append, List.pairwise_cons]
      refine ⟨?_, ih⟩
      intro q hq
      rcases List.mem_append.mp hq with hr | hr
      · rw [List.eq_of_mem_replicate hr]
      · exact hb q hr
  induction e with
  | zero => simp
  | succ e ih =>
    have hsort := hSorted (e + 1)
    rw [List.replicate_succ, List.cons_append] at hsort
    have htail : List.replicate e r ++ rs ≠ [] := by simp [hne]
    have hstep := prepend_lower_rank a h₂ hEven hOdd r _ htail hsort
    rw [List.replicate_succ, List.cons_append, denote_cons, pow_succ]
    have hpow : 0 < (2 : ℕ) ^ r := by positivity
    have h₁ : (2 : ℕ) ^ e * 2 * (2 ^ r - 1) = 2 * (2 ^ e * (2 ^ r - 1)) := by ring
    have h₂' : (2 : ℕ) ^ e * 2 * a (denote rs) = 2 * (2 ^ e * a (denote rs)) := by ring
    rw [h₁, h₂']
    omega
theorem proper_suffix_surplus (a : ℕ → ℕ) (h₂ : a 2 = 1)
    (hEven : ∀ n, 2 ≤ n → a (2 * n) = 2 * a n)
    (hOdd : ∀ n, 1 ≤ n → a (2 * n + 1) = 1 + 2 * a (shiftDown (2 * n + 1)))
    (before after : List ℕ) (hb : before ≠ []) (ha : after ≠ [])
    (hpos : ∀ r ∈ before, 0 < r) (hs : (before ++ after).Pairwise (· ≤ ·))
    (hValue : denote (before ++ after) ≤ a (denote (before ++ after))) :
    denote after < a (denote after) := by
  induction before with
  | nil => contradiction
  | cons r tail ih =>
    have hr := hpos r (by simp)
    have hne : tail ++ after ≠ [] := by simp [ha]
    have hs' : (r :: (tail ++ after)).Pairwise (· ≤ ·) := by simpa using hs
    have hTail : denote (tail ++ after) < a (denote (tail ++ after)) := by
      by_contra! h
      have hBelow := prepend_odd_rank_stays_below a h₂ hEven hOdd r (tail ++ after)
        hne hs' hr h
      apply (not_lt_of_ge hValue)
      simpa only [List.cons_append, denote_cons] using hBelow
    by_cases ht : tail = []
    · simpa [ht] using hTail
    · exact ih ht (fun q hq => hpos q (by simp [hq])) (List.pairwise_cons.mp hs').2 hTail.le
theorem fixed_lower_rank_block_modEq (a : ℕ → ℕ) (h₂ : a 2 = 1)
    (hEven : ∀ n, 2 ≤ n → a (2 * n) = 2 * a n)
    (hOdd : ∀ n, 1 ≤ n → a (2 * n + 1) = 1 + 2 * a (shiftDown (2 * n + 1)))
    (r : ℕ) (rs : List ℕ) (hne : rs ≠ []) (hs : rs.Pairwise (· ≤ ·))
    (hb : ∀ q ∈ rs, r ≤ q) (e : ℕ)
    (hfix : a (denote (List.replicate e r ++ rs)) = denote (List.replicate e r ++ rs)) :
    2 ^ e * a (denote rs) + (2 ^ r - 1) ≡
      2 ^ e * (2 ^ r - 1) [MOD primeAt r ^ e] := by
  have hbEq := prepend_lower_rank_block a h₂ hEven hOdd r rs hne hs hb e
  have hDen : denote (List.replicate e r ++ rs) = primeAt r ^ e * denote rs := by
    simp [denote, List.map_replicate, List.prod_replicate]
  have hMod : a (denote (List.replicate e r ++ rs)) ≡ 0 [MOD primeAt r ^ e] := by
    rw [hfix, hDen, Nat.modEq_zero_iff_dvd]
    exact dvd_mul_right _ _
  rw [← hbEq]
  simpa using hMod.add (Nat.ModEq.refl (2 ^ e * (2 ^ r - 1)))

theorem two_order_mod243_checks :
    2 ^ 162 % 243 = 1 ∧ 2 ^ 81 % 243 ≠ 1 ∧ 2 ^ 54 % 243 ≠ 1 := by decide
theorem lower_rank_two_blocks_balance (a : ℕ → ℕ) (h₂ : a 2 = 1)
    (hEven : ∀ n, 2 ≤ n → a (2 * n) = 2 * a n)
    (hOdd : ∀ n, 1 ≤ n → a (2 * n + 1) = 1 + 2 * a (shiftDown (2 * n + 1)))
    (rs : List ℕ) (hne : rs ≠ []) (hs : rs.Pairwise (· ≤ ·))
    (hb : ∀ q ∈ rs, 2 ≤ q) (e f : ℕ) :
    a (denote (List.replicate e 1 ++ (List.replicate f 2 ++ rs))) + 3 * 2 ^ (e + f) =
      2 ^ (e + f) * a (denote rs) + 2 ^ (e + 1) + 1 := by
  have hsort : (List.replicate f 2 ++ rs).Pairwise (· ≤ ·) := by
    induction f with
    | zero => simpa using hs
    | succ f ih =>
      rw [List.replicate_succ, List.cons_append, List.pairwise_cons]
      refine ⟨?_, ih⟩
      intro q hq
      rcases List.mem_append.mp hq with hr | hr
      · rw [List.eq_of_mem_replicate hr]
      · exact hb q hr
  have hlower : ∀ q ∈ List.replicate f 2 ++ rs, 1 ≤ q := by
    intro q hq
    rcases List.mem_append.mp hq with hr | hr
    · rw [List.eq_of_mem_replicate hr]
      decide
    · exact (by decide : 1 ≤ 2).trans (hb q hr)
  have hmid := prepend_lower_rank_block a h₂ hEven hOdd 2 rs hne hs hb f
  have hfull := prepend_lower_rank_block a h₂ hEven hOdd 1
    (List.replicate f 2 ++ rs) (by simp [hne]) hsort hlower e
  norm_num at hmid hfull
  have hmul := congrArg (fun x => (2 : ℕ) ^ e * x) hmid
  simp only [Nat.mul_add, ← Nat.mul_assoc, ← pow_add] at hmul
  rw [pow_succ]
  omega

theorem fixed_two_blocks_modEq (a : ℕ → ℕ) (h₂ : a 2 = 1)
    (hEven : ∀ n, 2 ≤ n → a (2 * n) = 2 * a n)
    (hOdd : ∀ n, 1 ≤ n → a (2 * n + 1) = 1 + 2 * a (shiftDown (2 * n + 1)))
    (rs : List ℕ) (hne : rs ≠ []) (hs : rs.Pairwise (· ≤ ·))
    (hb : ∀ q ∈ rs, 2 ≤ q) (e f : ℕ)
    (hfix : a (denote (List.replicate e 1 ++ (List.replicate f 2 ++ rs))) =
      denote (List.replicate e 1 ++ (List.replicate f 2 ++ rs))) :
    2 ^ (e + f) * a (denote rs) + 2 ^ (e + 1) + 1 ≡
      3 * 2 ^ (e + f) [MOD 3 ^ e * 5 ^ f] := by
  have hBalance := lower_rank_two_blocks_balance a h₂ hEven hOdd rs hne hs hb e f
  have hDen : denote (List.replicate e 1 ++ (List.replicate f 2 ++ rs)) =
      3 ^ e * 5 ^ f * denote rs := by
    simp [denote, List.map_replicate, List.prod_replicate, primeAt, mul_assoc]
  have hMod : a (denote (List.replicate e 1 ++ (List.replicate f 2 ++ rs))) ≡
      0 [MOD 3 ^ e * 5 ^ f] := by
    rw [hfix, hDen, Nat.modEq_zero_iff_dvd]
    exact dvd_mul_right _ _
  rw [← hBalance]
  simpa using hMod.add (Nat.ModEq.refl (3 * 2 ^ (e + f)))
end A243071RankCode
