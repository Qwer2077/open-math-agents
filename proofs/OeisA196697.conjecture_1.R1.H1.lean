import OMAReductions.R_OeisA196697_conjecture_1_R1

/-!
# A196697, exponents up to 22

The witnesses from the original proof by @dogaozden are encoded by the smaller
exponent and the sign pattern.
-/

theorem OMA.A196697.key (n k m : ℕ) (hk : k < n)
    (hm : m = 2 ^ n + 2 ^ k + 1 ∨ m = 2 ^ n + 2 ^ k - 1 ∨ m = 2 ^ n - 2 ^ k + 1 ∨ m = 2 ^ n - 2 ^ k - 1)
    (hp : m.Prime) : 0 < OeisA196697.a n := by
  unfold OeisA196697.a
  dsimp only
  apply Finset.card_pos.2
  refine ⟨m, Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 hk, ?_⟩, hp⟩⟩
  rcases hm with h | h | h | h <;> simp [h]

private def smallerExponent (n : ℕ) : ℕ :=
  ([0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1] : List ℕ)[n - 1]!

private def candidate (n : ℕ) : ℕ :=
  let a := 2 ^ n
  let b := 2 ^ smallerExponent n
  match ([1, 3, 0, 0, 2, 0, 0, 1, 3, 3, 0, 0, 2, 3, 0, 0, 2, 0, 2, 3, 3, 3] : List ℕ)[n - 1]! with
  | 0 => a + b + 1
  | 1 => a + b - 1
  | 2 => a - b + 1
  | _ => a - b - 1

-- The table records the smaller exponent and sign pattern. The checker computes
-- each candidate and certifies its primality with norm_num.
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA196697_conjecture_1_R1.H1 := by
  intro n hn hmax
  refine OMA.A196697.key n (smallerExponent n) (candidate n) ?_ ?_ ?_
  all_goals interval_cases n <;> norm_num [candidate, smallerExponent]
