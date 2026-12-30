import Mathlib
import Conjectures.Goldbach.FixedEvenGoldbachMultipleIntervalUpperSieve

open Finset

namespace ZpManyPositive

theorem density_of_moments (I : Finset ℕ) (F R : ℕ → ℝ) (X a K : ℝ)
    (hX : 0 < X) (ha : 0 < a) (hK : 0 < K) (hcard : (I.card : ℝ) ≤ X)
    (hbound : ∀ n ∈ I, F n ≤ R n)
    (hfirst : a * X ≤ ∑ n ∈ I, F n)
    (hsecond : ∑ n ∈ I, R n ^ 2 ≤ K * X) :
    a^2 / (4*K) * X ≤ ((I.filter fun n => a/2 ≤ F n).card : ℝ) := by
  classical
  let E := I.filter fun n => a/2 ≤ F n
  have hEI : E ⊆ I := filter_subset _ _
  have hsmall : (∑ n ∈ I \ E, F n) ≤ (a/2)*X := by
    calc
      _ ≤ ∑ _ ∈ I \ E, a/2 := sum_le_sum fun n hn => by
        obtain ⟨hnI, hnE⟩ := mem_sdiff.mp hn
        exact le_of_lt (lt_of_not_ge fun hh => hnE (mem_filter.mpr ⟨hnI,hh⟩))
      _ = ((I \ E).card:ℝ)*(a/2) := by simp
      _ ≤ X*(a/2) := mul_le_mul_of_nonneg_right
        ((show ((I \ E).card : ℝ) ≤ I.card by exact_mod_cast card_le_card (sdiff_subset : I \ E ⊆ I)).trans hcard)
        (by positivity)
      _ = (a/2)*X := mul_comm ..
  have hlower : a/2*X ≤ ∑ n ∈ E, R n := by
    have hsplit := sum_sdiff hEI (f:=F)
    have hb : (∑ n ∈ E,F n) ≤ ∑ n ∈ E,R n :=
      sum_le_sum fun n hn => hbound n (hEI hn)
    linarith
  have hsquared : (a/2*X)^2 ≤ (E.card:ℝ)*(K*X) := by
    refine ((pow_le_pow_left₀ (by positivity : 0 ≤ a/2*X) hlower 2).trans
      (sq_sum_le_card_mul_sum_sq (s:=E) (f:=R))).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (sum_le_sum_of_subset_of_nonneg hEI (fun n _ _ => sq_nonneg (R n))).trans hsecond
  have hm : a^2 * X * X ≤ ((E.card:ℝ)*(4*K))*X := by nlinarith only [hsquared]
  have hh := le_of_mul_le_mul_right hm hX
  change a^2 / (4*K) * X ≤ (E.card : ℝ)
  rw [div_mul_eq_mul_div₀]
  exact (div_le_iff₀ (show 0 < 4*K by positivity)).mpr hh

end ZpManyPositive

namespace ZpManyPositive

open DirichletCharacter

theorem character_pair (N a b : ℕ) [NeZero N] (ha : a.Coprime N)
    (ha0 : 0 < a) (haN : a < N) (hbN : b < N) :
    (∑ χ : DirichletCharacter ℂ N, χ (-1) * star (χ a) * χ b) =
      if a + b = N then (N.totient : ℂ) else 0 := by
  have he : ((a : ZMod N) = -(b : ZMod N)) ↔ a + b = N := by
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    constructor
    · intro h
      obtain ⟨k,hk⟩ := h
      have hk1 : 0 < k := by
        by_contra! hzero
        have : k = 0 := by omega
        simp [this] at hk
        omega
      have hk2 : k < 2 := by
        by_contra! hle
        have hm := Nat.mul_le_mul_left N hle
        omega
      have : k = 1 := by omega
      simpa [this] using hk
    · intro h
      rw [h]
  have hu : IsUnit (a : ZMod N) := (ZMod.isUnit_iff_coprime a N).mpr ha
  have hterm (χ : DirichletCharacter ℂ N) :
      χ (-1) * star (χ a) * χ b =
        χ ((a : ZMod N)⁻¹) * χ (-(b : ZMod N)) := by
    have hmul : ((a : ZMod N)⁻¹) * (a : ZMod N) = 1 :=
      (ZMod.inv_mul_eq_one_of_isUnit hu _).mpr rfl
    have eq : χ ((a : ZMod N)⁻¹) * χ (a : ZMod N) = 1 := by
      rw [← map_mul, hmul,map_one]
    have hne : χ (a : ZMod N) ≠ 0 := (hu.map χ).ne_zero
    have hv : (χ (a : ZMod N))⁻¹ = χ ((a : ZMod N)⁻¹) := by
      apply mul_right_cancel₀ hne
      rw [inv_mul_cancel₀ hne,eq]
    rw [MulChar.star_apply',MulChar.inv_apply_eq_inv',hv]
    rw [show -(b : ZMod N) = -1 * (b : ZMod N) by simp, map_mul]
    ring
  simp_rw [hterm]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
  by_cases h : a+b=N
  · rw [if_pos (he.mpr h),if_pos h]
  · rw [if_neg (fun t => h (he.mp t)),if_neg h]

theorem weight_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1/2) :
    0 ≤ x^4*(1-2*x) ∧ x^4*(1-2*x) ≤ x/64 := by
  have h₁ : 0 ≤ 1-2*x := by linarith
  have h₂ : x^3*(1-2*x) ≤ 1/64 := by
    have hp : 0 ≤ (x-3/8)^2*(2*x^2+x/2+3/32) := by positivity
    nlinarith only [hp]
  refine ⟨by positivity,?_⟩
  calc
    x^4*(1-2*x) = x*(x^3*(1-2*x)) := by ring
    _ ≤ x*(1/64) := mul_le_mul_of_nonneg_left h₂ hx0
    _ = x/64 := by ring

theorem semiprime_log_ratio {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    let x := Real.log ((p*q).minFac : ℝ) / Real.log ((p*q : ℕ) : ℝ)
    0 ≤ x ∧ x ≤ 1/2 := by
  have hpq : 1 < p*q := by
    nlinarith [hp.two_le,hq.two_le,Nat.mul_le_mul hp.two_le hq.two_le]
  have hlog : 0 < Real.log ((p*q : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast hpq)
  have hf : 1 ≤ (p*q).minFac :=
    (by decide : 1 ≤ 2).trans (Nat.minFac_prime (by omega : p*q ≠ 1)).two_le
  have hfp : (p*q).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  have hfq : (p*q).minFac ≤ q := Nat.minFac_le_of_dvd hq.two_le (dvd_mul_left q p)
  have ha := Real.log_le_log (by exact_mod_cast (show 0 < (p*q).minFac by omega))
    (by exact_mod_cast hfp : ((p*q).minFac : ℝ) ≤ (p:ℝ))
  have hb := Real.log_le_log (by exact_mod_cast (show 0 < (p*q).minFac by omega))
    (by exact_mod_cast hfq : ((p*q).minFac : ℝ) ≤ (q:ℝ))
  have hc : Real.log ((p*q : ℕ) : ℝ) = Real.log (p:ℝ) + Real.log (q:ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hq.ne_zero)]
  refine ⟨div_nonneg (Real.log_nonneg (by exact_mod_cast hf)) hlog.le,?_⟩
  apply (div_le_iff₀ hlog).mpr
  rw [hc]
  linarith

end ZpManyPositive

namespace ZpManyPositive

noncomputable def transform (N : ℕ) (I : Finset ℕ) (g : ℕ → ℝ)
    (χ : DirichletCharacter ℂ N) : ℂ :=
  ∑ m ∈ I, (g m : ℂ) * star (χ m)

noncomputable def moment (N : ℕ) [NeZero N] (I : Finset ℕ) (g d : ℕ → ℝ) : ℝ :=
  (∑ χ : DirichletCharacter ℂ N,
    χ (-1) * transform N I g χ * star (transform N I d χ)).re / (N.totient : ℝ)

theorem moment_eq (N : ℕ) [NeZero N] (I : Finset ℕ) (g d : ℕ → ℝ)
    (hI : ∀ a ∈ I, 0 < a ∧ a < N ∧ a.Coprime N)
    (hreflect : ∀ a ∈ I, N-a ∈ I) :
    moment N I g d = ∑ a ∈ I, g a * d (N-a) := by
  classical
  have expand (χ : DirichletCharacter ℂ N) :
      χ (-1) * transform N I g χ * star (transform N I d χ) =
        ∑ a ∈ I, ∑ b ∈ I, ((g a : ℂ) * (d b : ℂ)) *
          (χ (-1) * star (χ a) * χ b) := by
    calc
      _ = ∑ a ∈ I, (χ (-1) * ((g a : ℂ) * star (χ a))) *
          star (transform N I d χ) := by
        rw [← sum_mul, ← mul_sum]
        rfl
      _ = _ := by
        apply sum_congr rfl
        intro a ha
        rw [transform,star_sum,mul_sum]
        apply sum_congr rfl
        intro b hb
        simp only [star_mul,star_star]
        simp only [Complex.star_def,Complex.conj_ofReal]
        ring
  have eq :
      (∑ χ : DirichletCharacter ℂ N,
        χ (-1) * transform N I g χ * star (transform N I d χ)) =
      (∑ a ∈ I, ((g a * d (N-a) : ℝ) : ℂ)) * (N.totient : ℂ) := by
    simp_rw [expand]
    rw [sum_comm]
    simp_rw [sum_comm (s:=Finset.univ),← mul_sum,sum_mul]
    apply sum_congr rfl
    intro a ha
    have term (b : ℕ) (hb : b ∈ I) :
        (∑ χ : DirichletCharacter ℂ N, χ (-1) * star (χ a) * χ b) =
          if a+b=N then (N.totient : ℂ) else 0 :=
      character_pair N a b (hI a ha).2.2 (hI a ha).1 (hI a ha).2.1 (hI b hb).2.1
    rw [sum_congr rfl (fun b hb => congrArg (((g a : ℂ)*(d b : ℂ)) * ·) (term b hb))]
    rw [sum_eq_single_of_mem (N-a) (hreflect a ha)]
    · have hn : a+(N-a)=N := by have := (hI a ha).2.1; omega
      simp [hn]
    · intro b hb hn
      have ne : a+b≠N := by
        intro h
        apply hn
        omega
      simp [ne]
  unfold moment
  rw [eq]
  have hn : (N.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))).ne'
  rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  simp [hn]

end ZpManyPositive

namespace ZpManyPositive

noncomputable def evenWindow (X : ℕ) : Finset ℕ :=
  (Ioc X (2*X)).filter Even

theorem frozen_density_of_moments (G : ℕ → ℝ) (a K : ℝ)
    (ha : 0 < a) (hK : 0 < K) (X₀ : ℕ) (h₀ : 8 ≤ X₀)
    (h : ∀ X : ℕ, X₀ ≤ X →
      ∃ R : ℕ → ℝ,
        (∀ n ∈ evenWindow X, Real.log (X:ℝ)^2 / X * G n ≤ R n) ∧
        a*(X:ℝ) ≤ ∑ n ∈ evenWindow X, Real.log (X:ℝ)^2 / X * G n ∧
        (∑ n ∈ evenWindow X, R n ^ 2) ≤ K*(X:ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∃ Y : ℕ, 8 ≤ Y ∧ ∀ X : ℕ, Y ≤ X →
      c*(X:ℝ) ≤ (((Ioc X (2*X)).filter fun n : ℕ =>
        Even n ∧ c*(n:ℝ) ≤ Real.log (n:ℝ)^2 * G n).card:ℝ) := by
  classical
  let c := min (a/4) (a^2/(4*K))
  have hca : c ≤ a/4 := min_le_left _ _
  have hcK : c ≤ a^2/(4*K) := min_le_right _ _
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c,hc,X₀,h₀,?_⟩
  intro X hX
  let F (n : ℕ) := Real.log (X:ℝ)^2 / X * G n
  let E := (evenWindow X).filter fun n => a/2 ≤ F n
  have hx1 : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hx : (0:ℝ) < X := zero_lt_one.trans hx1
  have hcard : ((evenWindow X).card:ℝ) ≤ X := by
    exact_mod_cast (calc
      (evenWindow X).card ≤ (Ioc X (2*X)).card := card_filter_le _ _
      _ = X := by rw [Nat.card_Ioc]; omega)
  obtain ⟨R,hR,hF,hS⟩ := h X hX
  have hE : a^2/(4*K)*(X:ℝ) ≤ (E.card:ℝ) :=
    density_of_moments (evenWindow X) F R X a K hx ha hK hcard hR hF hS
  refine (mul_le_mul_of_nonneg_right hcK hx.le).trans (hE.trans ?_)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hn, hF⟩ := mem_filter.mp hn
  obtain ⟨hn, hp⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hn,hp,?_⟩
  obtain ⟨hnlo,hnhi⟩ := mem_Ioc.mp hn
  have hnloR : (X:ℝ) ≤ n := by exact_mod_cast hnlo.le
  have hnhiR : (n:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast hnhi
  have hlog := Real.log_pos hx1
  have hg : 0 ≤ G n := by
    by_contra! hg
    have : F n < 0 := mul_neg_of_pos_of_neg (div_pos (pow_pos hlog _) hx) hg
    linarith
  have hlarge : a/2*(X:ℝ) ≤ Real.log (X:ℝ)^2 * G n := by
    change a/2 ≤ Real.log (X:ℝ)^2 / X * G n at hF
    rw [div_mul_eq_mul_div₀] at hF
    exact (le_div_iff₀ hx).mp hF
  calc
    c*(n:ℝ) ≤ (a/4)*(n:ℝ) := mul_le_mul_of_nonneg_right hca (by positivity)
    _ ≤ (a/4)*(2*(X:ℝ)) := mul_le_mul_of_nonneg_left hnhiR (by positivity)
    _ = a/2*(X:ℝ) := by ring
    _ ≤ Real.log (X:ℝ)^2 * G n := hlarge
    _ ≤ Real.log (n:ℝ)^2 * G n := by
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hlog.le (Real.log_le_log hx hnloR) 2) hg

end ZpManyPositive

namespace ZpManyPositive

def central (N : ℕ) : Finset ℕ :=
  (range N).filter (fun p => N ≤ 4*p ∧ 4*p ≤ 3*N ∧ p.Coprime N)

def centralPrimes (N : ℕ) : Finset ℕ :=
  (central N).filter fun p => p.Prime ∧ (N-p).Prime

def primeBand (X : ℕ) : Finset ℕ :=
  (Ioc (X/2) X).filter Nat.Prime

theorem band_injection (X : ℕ) (hX : 8 ≤ X) :
    (primeBand X).offDiag.card ≤ ∑ n ∈ evenWindow X, (centralPrimes n).card := by
  classical
  let f (pq : ℕ × ℕ) : Σ _ : ℕ, ℕ := ⟨pq.1+pq.2,pq.1⟩
  have hf : Function.Injective f := by
    rintro ⟨p,q⟩ ⟨r,s⟩ h
    have ha := congrArg (fun z : Σ _ : ℕ, ℕ => z.1) h
    have hb := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) h
    change p+q=r+s at ha
    change p=r at hb
    have hc : q=s := by omega
    exact Prod.ext hb hc
  have hmap : Set.MapsTo f ((primeBand X).offDiag : Set (ℕ × ℕ))
      ((((evenWindow X).sigma centralPrimes) : Finset (Σ _ : ℕ, ℕ)) : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨p,q⟩ hpq
    change (p,q) ∈ (primeBand X).offDiag at hpq
    obtain ⟨hp,hq,hne⟩ := mem_offDiag.mp hpq
    obtain ⟨hp1,hpP⟩ := mem_filter.mp hp
    obtain ⟨hq1,hqP⟩ := mem_filter.mp hq
    obtain ⟨hpL,hpU⟩ := mem_Ioc.mp hp1
    obtain ⟨hqL,hqU⟩ := mem_Ioc.mp hq1
    change ⟨p+q,p⟩ ∈ (evenWindow X).sigma centralPrimes
    apply mem_sigma.mpr
    constructor
    · apply mem_filter.mpr
      change p+q ∈ Ioc X (2*X) ∧ Even (p+q)
      exact ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,
        (hpP.odd_of_ne_two (by omega)).add_odd (hqP.odd_of_ne_two (by omega))⟩
    · have hco : p.Coprime q := hpP.coprime_iff_not_dvd.mpr
        (fun h => hne ((Nat.dvd_prime hqP).mp h |>.resolve_left hpP.ne_one))
      have hc : p.Coprime (p+q) := by
        rw [add_comm,Nat.coprime_add_self_right]
        exact hco
      simp only [centralPrimes,central,mem_filter,mem_range]
      exact ⟨⟨by omega,by omega,by omega,hc⟩,hpP,by simpa using hqP⟩
  simpa only [card_sigma] using card_le_card_of_injOn f hmap hf.injOn

end ZpManyPositive

namespace ZpManyPositive
open FixedEvenIntervalSieve.CentralSelberg

theorem invSquaresAux (n : ℕ) :
    ∑ k ∈ range n, (1 : ℝ) / ((k:ℝ)+2)^2 ≤ 1 - 1/((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast at ih ⊢
    calc
      _ ≤ (1 - 1/((n:ℝ)+1)) + 1/((n:ℝ)+2)^2 := by
        exact add_le_add_left ih _
      _ ≤ 1 - 1/((n:ℝ)+1+1) := by
        push_cast
        field_simp
        nlinarith

theorem totientSquareLocal (p : ℕ) (hp : 2 ≤ p) :
    (localFactor p)^2 ≤ 1 + 6/(p:ℝ) := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have h₁ : (0:ℝ) < p := by linarith
  have h₂ : (0:ℝ) < p-1 := by linarith
  have h₃ : (0:ℝ) < 1-(p:ℝ)⁻¹ := by
    rw [sub_pos]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  unfold localFactor
  rw [← one_div, div_pow]
  apply (div_le_iff₀ (pow_pos h₃ 2)).mpr
  field_simp
  nlinarith [mul_nonneg (show (0:ℝ) ≤ p-2 by linarith)
    (show (0:ℝ) ≤ 4*p-3 by linarith)]

theorem totientSquareSum (T : ℕ) :
    (∑ n ∈ Ioc 0 T, ((n:ℝ)/n.totient)^2) ≤ T * Real.exp 6 := by
  classical
  let P := T.primesLE
  let w (S : Finset ℕ) : ℝ := ∏ p ∈ S, (6:ℝ)/p
  have hw (S : Finset ℕ) : 0 ≤ w S :=
    prod_nonneg fun _ _ => by positivity
  have hs (n : ℕ) (hn : n ∈ Ioc 0 T) : n.primeFactors ⊆ P := by
    intro p hp
    obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (mem_Ioc.mp hn).1 hd).trans
      (mem_Ioc.mp hn).2,hp'⟩
  have hN (n : ℕ) (hn : n ∈ Ioc 0 T) :
      ((n:ℝ)/n.totient)^2 ≤ ∑ S ∈ P.powerset,
        if S ⊆ n.primeFactors then w S else 0 := by
    rw [totientRatio_eq_prod n (mem_Ioc.mp hn).1, ← Finset.prod_pow]
    calc
      _ ≤ ∏ p ∈ n.primeFactors, (1+(6:ℝ)/p) := by
        apply prod_le_prod₀
        · exact fun _ _ => sq_nonneg _
        · exact fun p hp => totientSquareLocal p (Nat.prime_of_mem_primeFactors hp).two_le
      _ = ∑ S ∈ n.primeFactors.powerset,w S := Finset.prod_one_add _
      _ = _ := by
        rw [← sum_filter]
        congr 1
        ext S
        simp only [mem_filter,mem_powerset]
        exact ⟨fun h => ⟨h.trans (hs n hn),h⟩,And.right⟩
  have main : (∑ n ∈ Ioc 0 T, ((n:ℝ)/n.totient)^2) ≤
      T * (∏ p ∈ P, (1+(6:ℝ)/(p:ℝ)^2)) := calc
    _ ≤ ∑ n ∈ Ioc 0 T, ∑ S ∈ P.powerset, if S ⊆ n.primeFactors then w S else 0 :=
      sum_le_sum hN
    _ = ∑ S ∈ P.powerset, ∑ n ∈ Ioc 0 T, if S ⊆ n.primeFactors then w S else 0 :=
      sum_comm
    _ ≤ ∑ S ∈ P.powerset, (T:ℝ) * (∏ p ∈ S, (6:ℝ)/(p:ℝ)^2) := by
      apply sum_le_sum
      intro S hS
      let d := ∏ p ∈ S, p
      have hd : 0 < d := prod_pos fun p hp => (Nat.prime_of_mem_primesLE
        (mem_powerset.mp hS hp)).pos
      have hsub : ((Ioc 0 T).filter fun n => S ⊆ n.primeFactors) ⊆
          ((Ioc 0 T).filter fun n => d ∣ n) := by
        intro n hn
        obtain ⟨hn,hSn⟩ := mem_filter.mp hn
        exact mem_filter.mpr ⟨hn,(Finset.prod_dvd_prod_of_subset _ _ id hSn).trans
          (Nat.prod_primeFactors_dvd n)⟩
      have hcard : (((Ioc 0 T).filter fun n => S ⊆ n.primeFactors).card:ℝ) ≤ T/(d:ℝ) := by
        have hc := card_le_card hsub
        rw [Nat.Ioc_filter_dvd_card_eq_div] at hc
        have hc' : (((Ioc 0 T).filter fun n => S ⊆ n.primeFactors).card:ℝ) ≤
            ((T/d : ℕ):ℝ) := by exact_mod_cast hc
        exact hc'.trans Nat.cast_div_le
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hcard (hw S)).trans (le_of_eq ?_)
      rw [div_mul_eq_mul_div₀, mul_div_assoc]
      congr 1
      rw [show (d:ℝ) = ∏ p ∈ S, (p:ℝ) by simp [d]]
      dsimp [w]
      rw [← prod_div_distrib]
      apply prod_congr rfl
      intro p hp
      have h := (Nat.prime_of_mem_primesLE (mem_powerset.mp hS hp)).ne_zero
      field_simp [show (p:ℝ) ≠ 0 by exact_mod_cast h]
    _ = _ := by rw [← mul_sum, ← prod_one_add]
  refine main.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hpSum : ∑ p ∈ P, (1:ℝ)/(p:ℝ)^2 ≤ 1 := by
    have hSub : P ⊆ (range T).image (fun k : ℕ => k+2) := by
      intro p hp
      obtain ⟨hpT,hpp⟩ := Nat.mem_primesLE.mp hp
      exact mem_image.mpr ⟨p-2,mem_range.mpr (by have := hpp.two_le; omega),
        by have := hpp.two_le; omega⟩
    calc
      _ ≤ ∑ p ∈ (range T).image (fun k : ℕ => k+2), (1:ℝ)/(p:ℝ)^2 :=
        sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
      _ = ∑ k ∈ range T, (1:ℝ)/((k:ℝ)+2)^2 := by
        rw [sum_image (fun (a : ℕ) _ (b : ℕ) _ eq => by omega)]
        simp
      _ ≤ 1 := (invSquaresAux T).trans (by simp; positivity)
  calc
    _ ≤ ∏ p ∈ P, Real.exp (6/((p:ℝ)^2)) := by
      apply prod_le_prod₀ (fun _ _ => by positivity)
      exact fun p _ => by simpa only [add_comm] using
        (Real.add_one_le_exp (6/((p:ℝ)^2)))
    _ = Real.exp (6 * ∑ p ∈ P, (1:ℝ)/(p:ℝ)^2) := by
      rw [← Real.exp_sum, mul_sum]
      congr 1
      apply sum_congr rfl
      intro p hp
      ring
    _ ≤ Real.exp 6 := Real.exp_le_exp.mpr (by linarith)

end ZpManyPositive

namespace ZpManyPositive

theorem second_moment_majorant :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∃ X₀ : ℕ, 8 ≤ X₀ ∧
      ∀ X : ℕ, X₀ ≤ X →
        (∀ n ∈ evenWindow X,
          Real.log (X:ℝ)^2 / X * (centralPrimes n).card ≤
            2*C*((n:ℝ)/n.totient)) ∧
        (∑ n ∈ evenWindow X, (2*C*((n:ℝ)/n.totient))^2) ≤ K*X := by
  classical
  obtain ⟨C,hC,N₀,hN₀,hS⟩ :=
    Conjectures.Goldbach.FixedEvenGoldbachMultipleIntervalUpperSieve
  refine ⟨C,2*(2*C)^2*Real.exp 6,hC,by positivity,max 8 N₀,le_max_left ..,?_⟩
  intro X hX
  have h8 : 8 ≤ X := (le_max_left ..).trans hX
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  constructor
  · intro n hn
    obtain ⟨hw,hev⟩ := mem_filter.mp hn
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hw
    have hn₀ : N₀ ≤ n := ((le_max_right ..).trans hX).trans hlo.le
    have hnr : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hlogn : 0 < Real.log (n:ℝ) := Real.log_pos hnr
    have hlogx : 0 < Real.log (X:ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    have hs := hS n 1 0 n hn₀ hev (by decide) (by omega)
      (Real.rpow_le_self_of_one_le hnr.le (by norm_num)) le_rfl
    have hcard : ((centralPrimes n).card:ℝ) ≤ C*((n:ℝ)/n.totient) *
        (n:ℝ) / Real.log (n:ℝ)^2 := by
      let Q := (Ico 0 n).filter (fun p => p < n ∧ p.Prime ∧ (n-p).Prime)
      have hsub : centralPrimes n ⊆ Q := by
        intro p hp
        obtain ⟨hp,pp,qp⟩ := mem_filter.mp hp
        have hpn := mem_range.mp (mem_filter.mp hp).1
        simp [Q,hpn,pp,qp]
      have hh : (centralPrimes n).card ≤ Q.card := card_le_card hsub
      refine (show ((centralPrimes n).card:ℝ) ≤ Q.card by exact_mod_cast hh).trans ?_
      rw [← mul_div_assoc C (n:ℝ) (n.totient:ℝ)]
      simpa only [Q,one_mul,zero_add] using hs
    have her : (n:ℝ) / (X:ℝ) ≤ 2 := by
      apply (div_le_iff₀ hx).mpr
      exact_mod_cast hhi
    have hlogs : Real.log (X:ℝ)^2 / Real.log (n:ℝ)^2 ≤ 1 := by
      apply (div_le_one (pow_pos hlogn _)).mpr
      exact pow_le_pow_left₀ hlogx.le (Real.log_le_log hx (by exact_mod_cast hlo.le)) 2
    calc
      _ ≤ (Real.log (X:ℝ)^2 / X) * (C*((n:ℝ)/n.totient) *
          (n:ℝ) / Real.log (n:ℝ)^2) :=
        mul_le_mul_of_nonneg_left hcard (by positivity)
      _ = C*((n:ℝ)/n.totient) * ((n:ℝ)/X) *
            (Real.log (X:ℝ)^2 / Real.log (n:ℝ)^2) := by ring
      _ ≤ C*((n:ℝ)/n.totient)*2*1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left her (by positivity)) hlogs
          (by positivity) (by positivity)
      _ = _ := by ring
  · have hsub : evenWindow X ⊆ Ioc 0 (2*X) := by
      intro n hn
      obtain ⟨hn,_⟩ := mem_filter.mp hn
      obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hn
      exact mem_Ioc.mpr ⟨by omega,hhi⟩
    have ht := totientSquareSum (2*X)
    calc
      _ = (2*C)^2 * ∑ n ∈ evenWindow X, ((n:ℝ)/n.totient)^2 := by
        simp only [mul_pow, mul_sum]
      _ ≤ (2*C)^2 * ∑ n ∈ Ioc 0 (2*X), ((n:ℝ)/n.totient)^2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub
          (fun n _ _ => sq_nonneg ((n:ℝ)/n.totient))) (by positivity)
      _ ≤ (2*C)^2 * (↑(2*X) * Real.exp 6) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by push_cast; ring

end ZpManyPositive

namespace ZpManyPositive

theorem semiprime_factor_data {m p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hm : m = p*q) :
    m.minFac.Prime ∧ (m/m.minFac).Prime ∧ m.minFac ≤ m/m.minFac ∧
      m.minFac * (m/m.minFac) = m := by
  subst m
  have hm1 : p*q ≠ 1 := by
    have h := Nat.mul_le_mul hp.two_le hq.two_le
    omega
  have hmin := Nat.minFac_prime hm1
  have hmp := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  have hmq := Nat.minFac_le_of_dvd hq.two_le (dvd_mul_left q p)
  have hd := Nat.minFac_dvd (p*q)
  have hqf : (p*q).minFac = p ∨ (p*q).minFac = q := by
    rcases hmin.dvd_or_dvd hd with hd|hd
    · exact Or.inl ((Nat.dvd_prime hp).mp hd |>.resolve_left hmin.ne_one)
    · exact Or.inr ((Nat.dvd_prime hq).mp hd |>.resolve_left hmin.ne_one)
  refine ⟨hmin,?_,?_,Nat.mul_div_cancel' hd⟩
  · rcases hqf with h|h
    · simpa [h,Nat.mul_div_cancel_left _ hp.pos] using hq
    · simpa [h,Nat.mul_div_cancel _ hq.pos] using hp
  · rcases hqf with h|h
    · simpa [h,Nat.mul_div_cancel_left _ hp.pos] using hmq
    · simpa [h,Nat.mul_div_cancel _ hq.pos] using hmp

theorem central_positive {n p : ℕ} (hn : 0 < n) (hp : p ∈ central n) :
    0 < p ∧ p < n ∧ p.Coprime n := by
  obtain ⟨hp,h₁,_,hco⟩ := mem_filter.mp hp
  exact ⟨by omega,mem_range.mp hp,hco⟩

theorem central_reflect {n p : ℕ} (hn : 0 < n) (hp : p ∈ central n) :
    n-p ∈ central n := by
  obtain ⟨hp,h₁,h₂,hco⟩ := mem_filter.mp hp
  have hpn := mem_range.mp hp
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (by omega),by omega,by omega,?_⟩
  have h' := (Nat.coprime_sub_self_right hpn.le).mpr hco
  have h'' := Nat.coprime_add_self_left.mpr h'
  have he : p+(n-p)=n := by omega
  rw [he] at h''
  exact h''.symm

end ZpManyPositive

namespace ZpManyPositive
open FixedEvenIntervalSieve.CentralSelberg
open Filter Asymptotics
open scoped Topology

def Semi (m : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p*q

noncomputable def centralSemi (N : ℕ) : Finset ℕ := by
  classical
  exact (central N).filter (fun m => Semi m ∧ (N-m).Prime)

noncomputable def loss (m : ℕ) : ℝ :=
  let x := Real.log (m.minFac : ℝ) / Real.log (m : ℝ)
  x^4*(1-2*x)

theorem loss_nonneg {m : ℕ} (hm : Semi m) : 0 ≤ loss m := by
  obtain ⟨p,q,hp,hq,rfl⟩ := hm
  have h := semiprime_log_ratio hp hq
  exact (weight_bound h.1 h.2).1

noncomputable def totalLoss (n : ℕ) : ℝ :=
  ∑ m ∈ centralSemi n, loss m

noncomputable def gapValue (n : ℕ) : ℝ :=
  (centralPrimes n).card - totalLoss n

noncomputable def semiRange (X T : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 T).filter fun m => X < 4*m ∧ Semi m

theorem totalLoss_le_rectangle (X T : ℕ) (hT : 3*X ≤ 2*T) :
    (∑ n ∈ evenWindow X, totalLoss n) ≤
      (T.primeCounting : ℝ) * ∑ m ∈ semiRange X T, loss m := by
  classical
  let S := (evenWindow X).sigma centralSemi
  let f (nm : Σ _ : ℕ, ℕ) : ℕ × ℕ := (nm.2,nm.1-nm.2)
  have hm (nm : Σ _ : ℕ, ℕ) (h : nm ∈ S) : nm.2 < nm.1 := by
    have hs := (mem_sigma.mp h).2
    exact mem_range.mp (mem_filter.mp (mem_filter.mp hs).1).1
  have hmap : S.image f ⊆ (semiRange X T) ×ˢ T.primesLE := by
    intro x hx
    obtain ⟨⟨n,m⟩,hnm,rfl⟩ := mem_image.mp hx
    obtain ⟨hn,hm⟩ := mem_sigma.mp hnm
    dsimp only at hn hm
    obtain ⟨hn',_⟩ := mem_filter.mp hn
    obtain ⟨hnlo,hnhi⟩ := mem_Ioc.mp hn'
    obtain ⟨hm',hsemi,hpr⟩ := mem_filter.mp hm
    obtain ⟨hp,hlo,hhi,_⟩ := mem_filter.mp hm'
    change (m,n-m) ∈ (semiRange X T) ×ˢ T.primesLE
    have hpN : m < n := mem_range.mp hp
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
      by omega,hsemi⟩,Nat.mem_primesLE.mpr ⟨by omega,hpr⟩⟩
  have hinj : Set.InjOn f (S : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨n,m⟩ hnm ⟨k,l⟩ hkl h
    have a := hm _ hnm
    have b := hm _ hkl
    change (m,n-m) = (l,k-l) at h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    dsimp at a b h₁ h₂
    have hn : n=k := by omega
    cases hn
    cases h₁
    rfl
  calc
    _ = ∑ x ∈ S.image f, loss x.1 := by
      rw [sum_image hinj]
      exact sum_sigma' (evenWindow X) centralSemi (fun _ m => loss m)
    _ ≤ ∑ x ∈ (semiRange X T) ×ˢ T.primesLE, loss x.1 :=
      sum_le_sum_of_subset_of_nonneg hmap (fun x hx _ =>
        loss_nonneg (mem_filter.mp (mem_product.mp hx).1).2.2)
    _ = _ := by
      rw [sum_product]
      simp only [sum_const, nsmul_eq_mul, Nat.primesLE_card_eq_primeCounting, mul_sum]

theorem weighted_semis_le (X T y : ℕ) (hX : (1:ℝ) < (X:ℝ)/4)
    (hy : T.sqrt ≤ y) :
    (∑ m ∈ semiRange X T, loss m) ≤
      ∑ p ∈ y.primesLE, (Real.log p / (64 * Real.log ((X:ℝ)/4))) *
        ((T/p).primeCounting : ℝ) := by
  classical
  let D := semiRange X T
  let S := y.primesLE.sigma fun p => (T/p).primesLE
  let d (m : ℕ) : Σ _ : ℕ, ℕ := ⟨m.minFac,m/m.minFac⟩
  have data (m : ℕ) (hm : m ∈ D) :
      m.minFac.Prime ∧ (m/m.minFac).Prime ∧ m.minFac ≤ m/m.minFac ∧
        m.minFac*(m/m.minFac)=m := by
    obtain ⟨p,q,hp,hq,hm⟩ := (mem_filter.mp hm).2.2
    exact semiprime_factor_data hp hq hm
  have hmap : D.image d ⊆ S := by
    intro z hz
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hz
    obtain ⟨hp,hq,hle,he⟩ := data m hm
    have hmT := (mem_Icc.mp (mem_filter.mp hm).1).2
    have hm2 : m.minFac*m.minFac ≤ T := (Nat.mul_le_mul_left _ hle).trans (he.trans_le hmT)
    have hpY : m.minFac ≤ y := (Nat.le_sqrt.mpr hm2).trans hy
    have hqT : m/m.minFac ≤ T/m.minFac := by
      apply Nat.le_div_iff_mul_le hp.pos |>.mpr
      simpa [mul_comm] using he.trans_le hmT
    exact mem_sigma.mpr ⟨Nat.mem_primesLE.mpr ⟨hpY,hp⟩,Nat.mem_primesLE.mpr ⟨hqT,hq⟩⟩
  have hinj : Set.InjOn d (D : Set ℕ) := by
    intro a ha b hb e
    have eq := congrArg (fun z : Σ _ : ℕ, ℕ => z.1*z.2) e
    exact (data a ha).2.2.2.symm.trans (eq.trans (data b hb).2.2.2)
  have hlog := Real.log_pos hX
  let w (z : Σ _ : ℕ, ℕ) : ℝ := Real.log z.1 / (64 * Real.log ((X:ℝ)/4))
  calc
    _ ≤ ∑ m ∈ D, w (d m) := by
      apply sum_le_sum
      intro m hm
      obtain ⟨p,q,hp,hq,he⟩ := (mem_filter.mp hm).2.2
      have hratio : 0 ≤ Real.log (m.minFac:ℝ)/Real.log (m:ℝ) ∧
          Real.log (m.minFac:ℝ)/Real.log (m:ℝ) ≤ 1/2 :=
        he ▸ semiprime_log_ratio hp hq
      have hmgt : (X:ℝ)/4 < m := by
        apply (div_lt_iff₀ (by norm_num : (0:ℝ)<4)).mpr
        exact_mod_cast (mul_comm 4 m ▸ (mem_filter.mp hm).2.1)
      have hl := Real.log_le_log (by linarith) hmgt.le
      have hlogm : 0 < Real.log (m:ℝ) := hlog.trans_le hl
      have hp0 : 0 ≤ Real.log (m.minFac:ℝ) :=
        Real.log_nonneg (by exact_mod_cast (data m hm).1.one_le)
      calc
        loss m ≤ (Real.log (m.minFac:ℝ)/Real.log (m:ℝ))/64 :=
          (weight_bound hratio.1 hratio.2).2
        _ ≤ w (d m) := by
          dsimp [w,d]
          rw [div_div, mul_comm (Real.log (m:ℝ))]
          exact div_le_div_of_nonneg_left hp0 (by positivity)
            (mul_le_mul_of_nonneg_left hl (by norm_num))
    _ = ∑ z ∈ D.image d, w z := (sum_image hinj).symm
    _ ≤ ∑ z ∈ S, w z := by
      apply sum_le_sum_of_subset_of_nonneg hmap
      intro z hz _
      have hp := Nat.prime_of_mem_primesLE (mem_sigma.mp hz).1
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) (by positivity)
    _ = _ := by
      rw [sum_sigma]
      simp [w,sum_const,nsmul_eq_mul,Nat.primesLE_card_eq_primeCounting,mul_comm]

end ZpManyPositive

namespace ZpManyPositive
open Filter Asymptotics FixedEvenIntervalSieve.CentralSelberg
open scoped Topology

theorem primeCounting_estimates :
    ∃ Y : ℝ, 2 ≤ Y ∧ ∀ x : ℝ, Y ≤ x →
      (99/100 : ℝ) * (x / Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) ∧
        (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (101/100 : ℝ) * (x / Real.log x) := by
  have hnz : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact (div_pos (zero_lt_one.trans hx) (Real.log_pos hx)).ne'
  have h := (isEquivalent_iff_tendsto_one hnz).mp Nat.isEquivalent_primeCounting
  have lo := (tendsto_order.mp h).1 (99/100 : ℝ) (by norm_num)
  have hi := (tendsto_order.mp h).2 (101/100 : ℝ) (by norm_num)
  obtain ⟨y,hy⟩ := eventually_atTop.mp (lo.and hi)
  refine ⟨max 2 y,le_max_left ..,?_⟩
  intro x hx
  have hx2 := (le_max_left 2 y).trans hx
  have ht : 0 < x/Real.log x := div_pos (by linarith) (Real.log_pos (by linarith))
  obtain ⟨a,b⟩ := hy x ((le_max_right 2 y).trans hx)
  exact ⟨((lt_div_iff₀ ht).mp a).le, ((div_lt_iff₀ ht).mp b).le⟩

theorem band_card_eq (X : ℕ) :
    (primeBand X).card = X.primeCounting - (X/2).primeCounting := by
  have hh : primeBand X = X.primesLE \ (X/2).primesLE := by
    apply Finset.ext
    intro p
    refine Iff.trans ?_ (Finset.mem_sdiff (s := X.primesLE) (t := (X/2).primesLE)).symm
    rw [Nat.mem_primesLE,Nat.mem_primesLE]
    simp only [primeBand,mem_filter,mem_Ioc]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,hp⟩
      exact ⟨⟨h₂,hp⟩,fun h => (not_le.mpr h₁) h.1⟩
    · rintro ⟨⟨h₁,hp⟩,hnot⟩
      exact ⟨⟨lt_of_not_ge fun h => hnot ⟨h,hp⟩,h₁⟩,hp⟩
  rw [hh,card_sdiff_of_subset (Nat.primesLE_mono (by omega)),Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting]

theorem lower_band {X : ℕ} {Y : ℝ}
    (hπ : ∀ x : ℝ, Y ≤ x →
      (99/100 : ℝ)*(x/Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) ∧
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (101/100 : ℝ)*(x/Real.log x))
    (hY : 2 ≤ Y) (hxY : Y ≤ (X:ℝ)/2)
    (hlog : (99/100 : ℝ)*Real.log (X:ℝ) ≤ Real.log ((X:ℝ)/2)) :
    (47/100 : ℝ)*((X:ℝ)/Real.log X) ≤ (primeBand X).card := by
  have hx : (1:ℝ) < X := by linarith
  have hl := Real.log_pos hx
  have hhalf : (X:ℝ)/2 / Real.log ((X:ℝ)/2) ≤
      (50/99 : ℝ) * ((X:ℝ)/Real.log X) := by
    have hhalf₀ : 0 < Real.log ((X:ℝ)/2) := by linarith
    apply (div_le_iff₀ hhalf₀).mpr
    calc
      (X:ℝ)/2 = (50/99 : ℝ) * ((X:ℝ)/Real.log X) *
        ((99/100 : ℝ)*Real.log X) := by field_simp <;> norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
  have hcount₁ := (hπ X (by linarith)).1
  have hcount₂ := (hπ ((X:ℝ)/2) hxY).2
  rw [Nat.floor_natCast] at hcount₁
  rw [show ⌊(X:ℝ)/2⌋₊ = X/2 from Nat.floor_div_eq_div _ _] at hcount₂
  have hdiv : (X/2).primeCounting ≤ X.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
    exact card_le_card (Nat.primesLE_mono (by omega))
  rw [band_card_eq, Nat.cast_sub hdiv]
  have ha := hcount₂.trans (mul_le_mul_of_nonneg_left hhalf (by norm_num : (0:ℝ) ≤ 101/100))
  linarith [show 0 ≤ (X:ℝ)/Real.log X by positivity]

theorem positive_mass {X : ℕ} (hX : 8 ≤ X)
    (hband : (47/100 : ℝ)*((X:ℝ)/Real.log X) ≤ (primeBand X).card)
    (hlarge : (50:ℝ) ≤ (X:ℝ)/Real.log X) :
    (1/5 : ℝ)*((X:ℝ)/Real.log X)^2 ≤
      ∑ n ∈ evenWindow X, ((centralPrimes n).card:ℝ) := by
  let t : ℝ := (X:ℝ)/Real.log X
  let b : ℝ := (primeBand X).card
  have ht : 0 ≤ t := by linarith
  have hb : b ≥ (47/100 : ℝ)*t := hband
  have hb₂ : b-1 ≥ (45/100 : ℝ)*t := by linarith
  have hcard : 1 ≤ (primeBand X).card := by
    have : (1:ℝ) ≤ b := by linarith
    dsimp [b] at this
    exact_mod_cast this
  have hh : (1/5:ℝ)*t^2 ≤ b*(b-1) := calc
    _ ≤ ((47/100:ℝ)*t)*((45/100:ℝ)*t) := by nlinarith [sq_nonneg t]
    _ ≤ _ := mul_le_mul hb hb₂ (by positivity) (by linarith)
  have h := band_injection X hX
  have hc : ((primeBand X).offDiag.card:ℝ) =
      (b*(b-1)) := by
    rw [offDiag_card, ← Nat.mul_sub_one, Nat.cast_mul, Nat.cast_sub hcard]; rfl
  rw [← hc] at hh
  exact hh.trans (by exact_mod_cast h)

end ZpManyPositive

namespace ZpManyPositive
open Filter Asymptotics FixedEvenIntervalSieve.CentralSelberg
open scoped Topology

theorem negative_mass {X : ℕ} {Y : ℝ}
    (hπ : ∀ x : ℝ, Y ≤ x →
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (101/100 : ℝ)*(x/Real.log x))
    (hY : 2 ≤ Y) (hx : 8 ≤ X)
    (hX2 : Y^2 ≤ (X:ℝ))
    (hlog : (9/10 : ℝ)*Real.log (X:ℝ) ≤ Real.log ((X:ℝ)/4)) :
    (∑ n ∈ evenWindow X, totalLoss n) ≤
      (3/20 : ℝ)*((X:ℝ)/Real.log X)^2 := by
  classical
  let T := 2*X
  let y := T.sqrt
  let L := Real.log (X:ℝ)
  let M := Real.log (T:ℝ)
  let P := Real.log ((X:ℝ)/4)
  have hx' : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have htX : (X:ℝ) ≤ T := by exact_mod_cast (show X ≤ T by dsimp [T]; omega)
  have ht0 : 0 < (T:ℝ) := (zero_lt_one.trans hx').trans_le htX
  have hL : 0 < L := Real.log_pos hx'
  have hLM : L ≤ M := Real.log_le_log (zero_lt_one.trans hx') htX
  have hM : 0 < M := hL.trans_le hLM
  have hP : 0 < P := (mul_pos (by norm_num) hL).trans_le hlog
  have hy : 1 ≤ y := Nat.le_sqrt.mpr (by dsimp [T]; omega)
  have hy' : 0 < (y:ℝ) := by exact_mod_cast (show 0 < y by omega)
  have hys : (y:ℝ)^2 ≤ T := by
    exact_mod_cast (show y^2 ≤ T from by simpa [pow_two] using Nat.sqrt_le T)
  have hly : 2*Real.log (y:ℝ) ≤ M := by
    have h := Real.log_le_log (pow_pos hy' 2) hys
    simpa [Real.log_pow] using h
  have hpcount {p : ℕ} (hp : p ∈ y.primesLE) :
      ((T/p).primeCounting : ℝ) ≤
        ((101/50 : ℝ)*T/M) / (p:ℝ) := by
    obtain ⟨hple,hpP⟩ := Nat.mem_primesLE.mp hp
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hpP.pos
    have hp2 : (p:ℝ)^2 ≤ T :=
      (pow_le_pow_left₀ hp0.le (by exact_mod_cast hple) 2).trans hys
    have hTp : Y ≤ (T:ℝ)/p := by
      apply (le_div_iff₀ hp0).mpr
      by_contra! hh
      by_cases hq : Y ≤ (p:ℝ)
      · have hg := mul_le_mul_of_nonneg_right hq hp0.le
        nlinarith
      · have hg := mul_le_mul_of_nonneg_left (le_of_not_ge hq) (show 0 ≤ Y by linarith)
        nlinarith [hX2.trans htX]
    have hlogp : 2*Real.log (p:ℝ) ≤ M := by
      have h := Real.log_le_log (pow_pos hp0 2) hp2
      simpa [Real.log_pow] using h
    have hlogTp : M/2 ≤ Real.log ((T:ℝ)/p) := by
      rw [Real.log_div ht0.ne' hp0.ne']
      dsimp [M] at *
      linarith
    have hz : 0 < M/2 := by positivity
    have hh := hπ _ hTp
    rw [Nat.floor_div_eq_div] at hh
    calc
      _ ≤ (101/100 : ℝ)*(((T:ℝ)/p)/Real.log ((T:ℝ)/p)) := hh
      _ ≤ (101/100 : ℝ)*(((T:ℝ)/p)/(M/2)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) hz hlogTp) (by norm_num)
      _ = _ := by ring
  have hweak := weighted_semis_le X T y (by
    apply (lt_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    exact_mod_cast (show 4 < X by omega)) le_rfl
  have hsemi : ∑ m ∈ semiRange X T, loss m ≤
      (101/3200 : ℝ)*T/P := by
    refine hweak.trans ?_
    calc
      _ ≤ ∑ p ∈ y.primesLE, (Real.log (p:ℝ)/(64*P)) *
          (((101/50 : ℝ)*T/M)/(p:ℝ)) := by
        apply sum_le_sum
        intro p hp
        exact mul_le_mul_of_nonneg_left (hpcount hp) (div_nonneg
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le))
          (by positivity))
      _ = ((101/50 : ℝ)*T/M/(64*P)) *
          ∑ p ∈ y.primesLE, Real.log (p:ℝ)/(p:ℝ) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro p hp
        ring
      _ ≤ ((101/50 : ℝ)*T/M/(64*P)) * M :=
        mul_le_mul_of_nonneg_left ((weighted_harmonic y hy).trans hly) (by positivity)
      _ = _ := by field_simp [hM.ne',hP.ne'] <;> ring
  have hTY : Y ≤ (T:ℝ) := by
    have hY2 := hX2.trans htX
    nlinarith
  have hπT := hπ T hTY
  rw [Nat.floor_natCast] at hπT
  have hsum := totalLoss_le_rectangle X T (by dsimp [T]; omega)
  have hb : 0 ≤ ∑ m ∈ semiRange X T, loss m :=
    sum_nonneg fun m hm => loss_nonneg (mem_filter.mp hm).2.2
  calc
    _ ≤ (T.primeCounting:ℝ) * ∑ m ∈ semiRange X T, loss m := hsum
    _ ≤ ((101/100 : ℝ)*((T:ℝ)/M))*((101/3200 : ℝ)*T/P) :=
      mul_le_mul hπT hsemi hb (by positivity)
    _ ≤ ((101/100 : ℝ)*((T:ℝ)/L)) *
        ((101/3200 : ℝ)*T/((9/10 : ℝ)*L)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left ht0.le hL hLM) (by norm_num)
      · exact div_le_div_of_nonneg_left (by positivity) (by positivity) hlog
      · positivity
      · positivity
    _ ≤ _ := by
      dsimp [T,L]
      push_cast
      have e : (101/100 : ℝ)*(2*(X:ℝ)/Real.log X)*
          (101/3200*(2*(X:ℝ))/(9/10*Real.log X)) =
          (10201/72000 : ℝ)*((X:ℝ)/Real.log X)^2 := by
        field_simp [hL.ne'] <;> ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

end ZpManyPositive

namespace ZpManyPositive
open Filter Asymptotics
open scoped Topology

noncomputable def J (k m : ℕ) : ℝ := by
  classical
  exact if m.Prime ∨ Semi m then
    (Real.log (m.minFac:ℝ)/Real.log (m:ℝ))^k else 0

noncomputable def indicator (m : ℕ) : ℝ := if m.Prime then 1 else 0

theorem valuation_eq (n : ℕ) [NeZero n] (hn : 8 ≤ n) :
    2*moment n (central n) (J 5) indicator -
      moment n (central n) (J 4) indicator = gapValue n := by
  classical
  have hn0 : 0 < n := by omega
  have mEq (k : ℕ) := moment_eq n (central n) (J k) indicator
    (fun _ h => central_positive hn0 h) (fun _ h => central_reflect hn0 h)
  rw [mEq 5,mEq 4,mul_sum,← sum_sub_distrib]
  unfold gapValue totalLoss centralPrimes centralSemi
  rw [sum_filter]
  have hc : (((central n).filter fun p => p.Prime ∧ (n-p).Prime).card : ℝ) =
      ∑ p ∈ central n, if p.Prime ∧ (n-p).Prime then (1:ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [hc,← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  by_cases hnP : (n-p).Prime
  · by_cases hP : p.Prime
    · have hs : ¬ Semi p := by
        rintro ⟨u,v,hu,hv,rfl⟩
        exact Nat.not_prime_mul hu.ne_one hv.ne_one hP
      have hlog : Real.log (p:ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hP.one_lt)).ne'
      norm_num [J,indicator,hnP,hP,hs,hP.minFac_eq,hlog]
    · by_cases hS : Semi p
      · simp [J,indicator,hnP,hP,hS,loss]
        ring
      · simp [J,indicator,hnP,hP,hS]
  · simp [indicator,hnP]

theorem first_moment_normalized :
    ∃ X₀ : ℕ, 8 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      (1/20 : ℝ)*(X:ℝ) ≤ ∑ n ∈ evenWindow X,
        Real.log (X:ℝ)^2 / X * gapValue n := by
  classical
  obtain ⟨Y,hY,hπ⟩ := primeCounting_estimates
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp
    (Real.isLittleO_log_id_atTop.bound (show (0:ℝ)<1/50 by norm_num))
  let B : ℝ := max (max 8 (2*Y)) (max (Y^2)
    (max Z (Real.exp (max (100*Real.log 2) (10*Real.log 4)))))
  refine ⟨⌈B⌉₊,by exact_mod_cast ((show (8:ℝ) ≤ B by dsimp [B]; grind).trans (Nat.le_ceil B)),?_⟩
  intro X hX
  have hBX : B ≤ (X:ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast hX)
  have hx8 : 8 ≤ X := by
    exact_mod_cast ((show (8:ℝ) ≤ B by dsimp [B]; grind).trans hBX)
  have hx1 : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hx0 : (0:ℝ) < X := zero_lt_one.trans hx1
  have hlog : 0 < Real.log (X:ℝ) := Real.log_pos hx1
  have hthreshold : max (100*Real.log 2) (10*Real.log 4) ≤ Real.log (X:ℝ) := by
    apply (Real.le_log_iff_exp_le hx0).mpr
    exact (show Real.exp (max (100*Real.log 2) (10*Real.log 4)) ≤ B by
      dsimp [B]; grind).trans hBX
  have hlog2 : (99/100 : ℝ)*Real.log (X:ℝ) ≤ Real.log ((X:ℝ)/2) := by
    rw [Real.log_div hx0.ne' (by norm_num)]
    linarith [le_max_left (100*Real.log 2) (10*Real.log 4)]
  have hlog4 : (9/10 : ℝ)*Real.log (X:ℝ) ≤ Real.log ((X:ℝ)/4) := by
    rw [Real.log_div hx0.ne' (by norm_num)]
    linarith [le_max_right (100*Real.log 2) (10*Real.log 4)]
  have hX2 : Y^2 ≤ (X:ℝ) := (show Y^2 ≤ B by dsimp [B]; grind).trans hBX
  have hyhalf : Y ≤ (X:ℝ)/2 := by
    have ht := (show 2*Y ≤ B by dsimp [B]; grind).trans hBX
    linarith
  have hlarge : (50:ℝ) ≤ (X:ℝ)/Real.log X := by
    apply (le_div_iff₀ hlog).mpr
    have hh := hZ X ((show Z ≤ B by dsimp [B]; grind).trans hBX)
    change ‖Real.log (X:ℝ)‖ ≤ (1/50:ℝ)*‖(X:ℝ)‖ at hh
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hx0,abs_of_pos hlog] at hh
    linarith
  have hp := positive_mass hx8 (lower_band hπ hY hyhalf hlog2) hlarge
  have hm := negative_mass (fun x hx => (hπ x hx).2) hY hx8 hX2 hlog4
  have hgap : (1/20:ℝ)*((X:ℝ)/Real.log X)^2 ≤ ∑ n ∈ evenWindow X, gapValue n := by
    simp only [gapValue,sum_sub_distrib]
    linarith
  rw [← mul_sum]
  have hh := mul_le_mul_of_nonneg_left hgap
    (show 0 ≤ Real.log (X:ℝ)^2 / X by positivity)
  convert hh using 1 <;> field_simp [hlog.ne',hx0.ne'] <;> ring

end ZpManyPositive
