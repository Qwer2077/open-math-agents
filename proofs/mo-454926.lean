import OMAStatements.S_mo_454926

open CategoryTheory CategoryTheory.Limits HomologicalComplex

theorem OMA.solution : type_of% @OMA.S_mo_454926.main := by
  intro h
  let R := ModuleCat.of ℝ ℝ
  let S := ComplexShape.up ℤ
  let C := (single _ S 1).obj R
  obtain ⟨n, ⟨e⟩⟩ := h C
  have hz := isZero_single_obj_X S 0 (ModuleCat.of ℝ (Fin n → ℝ)) 1 (by decide)
  have hf : e.hom.f 1 = 0 := hz.eq_of_tgt _ _
  have hzC : IsZero (C.X 1) := (IsZero.iff_id_eq_zero _).2 (by
    simpa [C, hf, eq_comm] using e.homotopyHomInvId.comm 1)
  have hzR := hzC.of_iso (singleObjXSelf S 1 R).symm
  exact one_ne_zero ((ModuleCat.isZero_iff_subsingleton.mp hzR).elim (1 : ℝ) 0)
