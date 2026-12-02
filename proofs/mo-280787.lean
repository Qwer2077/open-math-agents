import OMAStatements.S_mo_280787

theorem OMA.solution : type_of% @OMA.S_mo_280787.main := by
  intro m₁ m₂ u v
  constructor
  · have hs := Real.hasDerivAt_sin 0
    have hc := Real.hasDerivAt_cos 0
    have ha := (hc.const_mul u).fun_add (hs.const_mul v)
    have hb := (hs.const_mul (-u)).fun_add (hc.const_mul v)
    have hE := (((ha.fun_pow 2).const_mul m₁).fun_add ((hb.fun_pow 2).const_mul m₂)).div_const 2
    apply hE.congr_deriv
    norm_num
    ring
  · simp [sub_ne_zero, and_assoc]
