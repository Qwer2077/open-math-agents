import OMAStatements.S_mo_512538

open OMA.S_mo_512538

theorem OMA.solution : type_of% @OMA.S_mo_512538.main := by
  intro p hp
  have h : Candidates p ⊆ Set.Icc (-(4*(p : ℤ))) (-1) := by
    intro D hD
    obtain ⟨hd,t,v,he⟩ := hD
    have hv : v ≠ 0 := by
      rintro rfl
      have htwo : (2 : ℤ) ∣ t ^ 2 := ⟨2 * (p : ℤ), by nlinarith⟩
      have heven : (2 : ℤ) ∣ t := (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow htwo
      obtain ⟨k, rfl⟩ := heven
      norm_num at he
      exact (Nat.prime_iff_prime_int.mp hp).not_isSquare ⟨k, by nlinarith⟩
    have hsq : 1 ≤ v^2 := by
      have := sq_pos_of_ne_zero hv
      omega
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ v^2 - 1 by omega) (show 0 ≤ -D by omega), sq_nonneg t]
    · omega
  exact ⟨h, Set.finite_Icc _ _ |>.subset h⟩
