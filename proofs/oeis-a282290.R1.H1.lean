-- Credit: @Qwer2077
import OMAReductions.R_oeis_a282290_R1

open OMA.S_oeis_a282290

private def isSqFreeB (v : ℕ) : Bool :=
  decide (1 < v) &&
    (List.range (Nat.sqrt v + 1)).all (fun d => decide (d < 2) || decide (v % (d * d) ≠ 0))

private lemma isSqFreeB_sound {v : ℕ} (h : isSqFreeB v = true) : IsSquarefreeGtOne v := by
  simp only [isSqFreeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true] at h
  rcases h with ⟨hv1, hdiv⟩
  refine ⟨hv1, fun x hx => ?_⟩
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_dvd_iff] at hx
    omega
  by_cases hx1 : x = 1
  · subst hx1; exact isUnit_one
  · have hx2 : 2 ≤ x := by omega
    have hsq : x * x ≤ v := Nat.le_of_dvd (by omega) hx
    have hxl : x < Nat.sqrt v + 1 := Nat.lt_succ_of_le (Nat.le_sqrt.mpr hsq)
    have hr := hdiv x hxl
    have hmod : v % (x * x) = 0 := Nat.mod_eq_zero_of_dvd hx
    omega

private lemma proper_pow_of_mem {u : ℕ} (hu : u ∈ ([4, 8, 9, 16, 25] : List ℕ)) :
    IsProperPrimePow u := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨2, 2, Nat.prime_iff.mp (by decide), by omega, by norm_num⟩, by decide⟩
  · exact ⟨⟨2, 3, Nat.prime_iff.mp (by decide), by omega, by norm_num⟩, by decide⟩
  · exact ⟨⟨3, 2, Nat.prime_iff.mp (by decide), by omega, by norm_num⟩, by decide⟩
  · exact ⟨⟨2, 4, Nat.prime_iff.mp (by decide), by omega, by norm_num⟩, by decide⟩
  · exact ⟨⟨5, 2, Nat.prime_iff.mp (by decide), by omega, by norm_num⟩, by decide⟩

private def checkA282290 (n : ℕ) : Bool :=
  ([4, 8, 9, 16, 25] : List ℕ).any (fun u => decide (u ≤ n) && isSqFreeB (n - u))

private theorem checkA282290_all :
    (List.range 201).all (fun n => decide (n ≤ 8) || checkA282290 n) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a282290_R1.H1 := by
  intro n hle hgt
  have hall := List.all_eq_true.mp checkA282290_all n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hall
  have hc : checkA282290 n = true := by
    rcases hall with h1 | h2
    · omega
    · exact h2
  simp only [checkA282290, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨u, humem, hun, hsq⟩
  unfold a
  rw [Finset.card_pos]
  exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    proper_pow_of_mem humem, isSqFreeB_sound hsq⟩⟩
