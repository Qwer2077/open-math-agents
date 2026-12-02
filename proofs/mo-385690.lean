import OMAStatements.S_mo_385690

theorem OMA.solution : type_of% @OMA.S_mo_385690.main := by
  rintro E _ _ _ ⟨C, α, ha, h⟩
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  exact hu (by simpa [Real.zero_rpow ha.ne'] using h u 0)
