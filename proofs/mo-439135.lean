import OMAStatements.S_mo_439135

theorem OMA.solution : type_of% @OMA.S_mo_439135.main := by
  intro V _ G c a b d hab had hbd hca hcb hcd hnab hnad hnbd
  rintro ⟨f, r, _, hr, hf⟩
  have near {x} (h : G.Adj c x) := (hf c x h.ne).mp h
  have far {x y} (ne : x ≠ y) (h : ¬ G.Adj x y) : r ≤ dist (f x) (f y) :=
    le_of_not_gt fun hd => h ((hf x y ne).mpr hd)
  have ha := near hca
  have hb := near hcb
  have hd := near hcd
  have hab' := far hab hnab
  have had' := far had hnad
  have hbd' := far hbd hnbd
  simp only [Real.dist_eq, abs_lt] at ha hb hd
  simp only [Real.dist_eq, le_abs] at hab' had' hbd'
  rcases hab' with h | h <;> rcases had' with k | k <;>
    rcases hbd' with l | l <;> linarith
