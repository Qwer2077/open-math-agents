import OMAReductions.R_oeis_a051250_R1

/-! Below 60, the only composite integer greater than one and coprime to 60 is 49. -/

private theorem primeOr49 : ∀ k : Fin 60, 1 < k.val → k.val.Coprime 60 →
    k.val.Prime ∨ k.val = 49 := by
  decide

open OMA.S_oeis_a051250 in
theorem OMA.solution : OMA.R_oeis_a051250_R1.H1 := by
  change IsTerm 60
  refine ⟨by decide, fun k hlo hhi hcop => ?_⟩
  rcases primeOr49 ⟨k, hhi⟩ hlo hcop with hp | h49
  · exact hp.isPrimePow
  · change k = 49 at h49
    rw [h49]
    exact ⟨7, 2, Nat.prime_iff.mp (by decide), by decide, rfl⟩
