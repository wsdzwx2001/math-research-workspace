import Mathlib

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 80000000 in
theorem Conjectures.Collatz.ResidueBlock0162Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 667518 = (1, 175, 98) ∧ (run 665215).2.1 = 278 ∧
        (∀ n : Nat, 663553 ≤ n → n ≤ 667648 → (run n).1 = 1 ∧ (run n).2.1 ≤ 278 ∧ 2 ^ (run n).2.1 * (3 ^ 98 * 667518) ≤ 2 ^ 175 * (3 ^ (run n).2.2 * n))) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · have checked : let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        ∀ i : Fin 4096,
          let n := 663553 + (i : Nat)
          (run n).1 = 1 ∧ (run n).2.1 ≤ 278 ∧
            2 ^ (run n).2.1 * (3 ^ 98 * 667518) ≤ 2 ^ 175 * (3 ^ (run n).2.2 * n) := by
      decide +kernel
    intro n hlo hhi
    let i : Fin 4096 := ⟨n - 663553, by omega⟩
    have hn : 663553 + (i : Nat) = n := by dsimp [i]; omega
    simpa only [hn] using checked i
