-- Credit: @Qwer2077
import OMAReductions.R_oeis_a113604_R1

open OMA.S_oeis_a113604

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

private def iterF : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => iterF k (f n)

private lemma iterF_eq : ∀ k n, iterF k n = f^[k] n
  | 0, _ => rfl
  | k + 1, n => by rw [iterF, iterF_eq k (f n), ← Function.iterate_succ_apply]

private def stepList : List ℕ :=
  [0, 1, 0, 0, 3, 0, 0, 0, 2, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 4, 0, 3, 0, 0, 2, 2, 0, 7, 0, 0, 0, 1, 0, 1, 1, 0, 0, 6, 0, 3, 0, 0, 0, 2, 0, 2, 0, 0, 5, 4, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 0, 4, 0, 6, 2, 0, 0, 3, 0, 3, 0, 0, 0, 5, 0, 1, 2, 0, 0, 3, 0, 2, 0, 0, 4, 2, 0, 2, 0, 0, 1, 1, 0, 1, 1, 0, 0, 3, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 4, 0, 3, 0, 0, 2, 2, 0, 2, 4, 0, 7, 1, 0, 1, 6, 0, 0, 1, 0, 3, 0, 0, 5, 2, 0, 2, 0, 0, 0, 4, 0, 1, 1, 0, 3, 1, 0, 4, 0, 0, 0, 2, 0, 7, 2, 0, 0, 3, 0, 1, 3, 0, 0, 6, 0, 1, 0, 0, 2, 5, 0, 2, 0, 0, 5, 14, 0, 4, 0, 0, 0, 1, 0, 1, 1, 0, 4, 4, 0, 13, 0, 0, 0, 3, 0, 3, 0, 0, 0, 12]

private def check113 : Bool :=
  (List.range 201).all fun n =>
    decide (n = 0 ∨ n % 3 = 0) || isPrimeB (iterF (stepList.getD n 0) n)

private theorem check113_ok : check113 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a113604_R1.H1 := by
  intro n hle hge hvan
  by_contra hndvd
  have hmod : n % 3 ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
  have h := List.all_eq_true.mp check113_ok n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  have hp : isPrimeB (iterF (stepList.getD n 0) n) = true := by
    rcases h with h1 | h2
    · omega
    · exact h2
  have hprime : (f^[stepList.getD n 0] n).Prime := by
    rw [← iterF_eq]
    exact isPrimeB_sound hp
  exact hvan (stepList.getD n 0) hprime
