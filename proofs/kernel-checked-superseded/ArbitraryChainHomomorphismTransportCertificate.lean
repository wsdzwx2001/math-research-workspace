import Mathlib

theorem Conjectures.MatmulRank.ArbitraryChainHomomorphismTransportCertificate : (∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (m n p r : ℕ),
  (∃ (A : Fin r → Fin m → Fin n → R) (B : Fin r → Fin n → Fin p → R) (C : Fin r → Fin m → Fin p → R),
    ∀ i i' j j' k k', (∑ q, A q i j * B q j' k * C q i' k') = if i = i' ∧ j = j' ∧ k = k' then 1 else 0) →
  (∃ (A : Fin r → Fin n → Fin p → S) (B : Fin r → Fin p → Fin m → S) (C : Fin r → Fin n → Fin m → S),
    ∀ i i' j j' k k', (∑ q, A q i j * B q j' k * C q i' k') = if i = i' ∧ j = j' ∧ k = k' then 1 else 0)) := by
  intro R S _ _ f m n p r ⟨A, B, C, h⟩
  refine ⟨fun q i j => f (B q i j), fun q j k => f (C q k j), fun q i k => f (A q k i), ?_⟩
  intro i i' j j' k k'
  have hh := congrArg f (h k' k i' i j j')
  simpa [map_sum, map_mul, mul_comm, mul_left_comm, mul_assoc, and_comm, and_left_comm, and_assoc, eq_comm] using hh
