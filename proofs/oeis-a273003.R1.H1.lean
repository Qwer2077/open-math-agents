import OMAReductions.R_oeis_a273003_R1

/-! The witness is the sixteenth Fibonacci number, with decimal digits 9, 8, 7. -/

open OMA.S_oeis_a273003 in
theorem OMA.solution : OMA.R_oeis_a273003_R1.H1 := by
  refine ⟨16, by decide, ?_⟩
  unfold IsDescendingDigits
  decide
