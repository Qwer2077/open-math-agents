-- Credit: @Qwer2077
import OMAReductions.R_oeis_a061358_R1

open OMA.S_oeis_a061358

private def isPrimeB (m : ℕ) : Bool :=
  decide (2 ≤ m) &&
    (List.range (Nat.sqrt m + 1)).all (fun d => decide (d < 2) || decide (m % d ≠ 0))

private lemma isPrimeB_sound {m : ℕ} (h : isPrimeB m = true) : m.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true] at h
  rcases h with ⟨hm2, hdiv⟩
  refine ⟨by rw [Nat.isUnit_iff]; omega, fun a b hab => ?_⟩
  by_cases ha1 : a = 1
  · exact Or.inl (by rw [ha1]; exact isUnit_one)
  by_cases hb1 : b = 1
  · exact Or.inr (by rw [hb1]; exact isUnit_one)
  exfalso
  have ha0 : a ≠ 0 := by intro h0; rw [h0, zero_mul] at hab; omega
  have hb0 : b ≠ 0 := by intro h0; rw [h0, mul_zero] at hab; omega
  have ha2 : 2 ≤ a := by omega
  have hb2 : 2 ≤ b := by omega
  by_cases hab_le : a ≤ b
  · have hsq : a * a ≤ m := by rw [hab]; exact Nat.mul_le_mul_left a hab_le
    have hr := hdiv a (Nat.lt_succ_of_le (Nat.le_sqrt.mpr hsq))
    have hmod : m % a = 0 := by rw [hab]; exact Nat.mul_mod_right a b
    omega
  · have hba_le : b ≤ a := by omega
    have hsq : b * b ≤ m := by rw [hab]; exact Nat.mul_le_mul_right b hba_le
    have hr := hdiv b (Nat.lt_succ_of_le (Nat.le_sqrt.mpr hsq))
    have hmod : m % b = 0 := by rw [hab]; exact Nat.mul_mod_left a b
    omega

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

private def checkGoldbach (n : ℕ) : Bool :=
  smallPrimes.any (fun q => decide (q ≤ n) && isPrimeB q && isPrimeB (2 * n - q))

private theorem checkGoldbach_all :
    (List.range 301).all (fun n => decide (n ≤ 1) || checkGoldbach n) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a061358_R1.H1 := by
  intro n hgt hle
  have hall := List.all_eq_true.mp checkGoldbach_all n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hall
  have hg : checkGoldbach n = true := by
    rcases hall with h1 | h2
    · omega
    · exact h2
  simp only [checkGoldbach, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
  rcases hg with ⟨q, _, ⟨hqn, hqp⟩, hpp⟩
  have hq : q.Prime := isPrimeB_sound hqp
  have hp : (2 * n - q).Prime := isPrimeB_sound hpp
  unfold a
  rw [Finset.card_pos]
  refine ⟨(2 * n - q, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩⟩
  · exact Finset.mem_range.mpr (by omega)
  · exact Finset.mem_range.mpr (by omega)
  · exact ⟨hp, hq, by omega, by omega⟩
