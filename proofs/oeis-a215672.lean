import OMAStatements.S_oeis_a215672

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a215672.main) := by
  intro h
  have hF : (617093 : ℕ).primeFactors = {43, 113, 127} := by
    rw [show (617093 : ℕ) = 43 * 113 * 127 by decide]
    simp (disch := decide) only [Nat.primeFactors_mul, (by decide : Nat.Prime 43).primeFactors,
      (by decide : Nat.Prime 113).primeFactors, (by decide : Nat.Prime 127).primeFactors]
    decide
  have hc := Nat.not_prime_of_dvd_of_ne (show 43 ∣ 617093 by decide) (by decide) (by decide)
  obtain ⟨q, hq, r, hr⟩ := h 617093 ⟨by decide, hc,
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
      simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      reduce_mod_char)⟩ (by rw [hF]; decide)
  grind
