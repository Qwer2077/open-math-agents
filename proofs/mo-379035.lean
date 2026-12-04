import OMAStatements.S_mo_379035

open OMA.S_mo_379035
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_379035.main) := by
  rintro ⟨e⟩
  have vanish (c : cycles) : c = 0 := by
    have hc := c.property
    change ∀ g h, c.val (mul g h) = c.val g + c.val h at hc
    have hid := hc (0,false) (0,false)
    simp [mul] at hid
    have refl (x : ℤ_[3]) : c.val (x,true) = 0 := by
      have h := hc (x,true) (x,true)
      simp [mul, hid] at h
      linear_combination -h / 2
    apply Subtype.ext
    ext ⟨x,b⟩
    cases b with
    | true => exact refl x
    | false =>
      have h := hc (x,true) (0,true)
      simpa [mul, refl] using h
  simpa using congrArg (fun c => (e c) 1) (vanish (e.symm LinearMap.id))
