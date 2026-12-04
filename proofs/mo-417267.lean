import OMAStatements.S_mo_417267

theorem OMA.solution : type_of% @OMA.S_mo_417267.main := by
  constructor
  · intro r x
    exact r.commutes x
  · intro K _ _ u d hd hu _ r pos a b
    have hn : algebraMap ℚ K d ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr hd.ne'
    have hnu : u ≠ 0 := by
      intro h
      apply hn
      simpa [h] using hu
    have signs : r u = u ∨ r u = -u :=
      mul_self_eq_mul_self_iff.mp (by rw [← map_mul, hu, map_neg, r.commutes])
    have hr : r u = -u := signs.resolve_left fun h => by
      have hp := pos u hnu
      rw [h, hu, map_neg, Algebra.trace_algebraMap, nsmul_eq_mul] at hp
      have : (0 : ℚ) ≤ (Module.finrank ℚ K : ℚ) * d := by positivity
      linarith
    rw [map_add, map_mul, r.commutes, r.commutes, hr]
    ring
