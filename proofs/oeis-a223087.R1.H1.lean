-- Credit: @Qwer2077
import OMAReductions.R_oeis_a223087_R1

open OMA.S_oeis_a223087

private def checkNot80 : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, cur => decide (cur ≠ 80) && checkNot80 k (f cur)

private lemma checkNot80_sound : ∀ k cur, checkNot80 k cur = true → ∀ j < k, f^[j] cur ≠ 80
  | 0, _, _, _, hj => by omega
  | k + 1, cur, h, 0, _ => by
    simp only [checkNot80, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  | k + 1, cur, h, j + 1, hj => by
    simp only [checkNot80, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Function.iterate_succ_apply]
    exact checkNot80_sound k (f cur) h.2 j (by omega)

private theorem checkNot80_299 : checkNot80 299 (f 80) = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a223087_R1.H1 := by
  intro n hle hge
  have h1 : a 1 = 80 := rfl
  rw [h1]
  unfold a
  have heq : n - 1 = (n - 2) + 1 := by omega
  rw [heq, Function.iterate_succ_apply]
  exact checkNot80_sound 299 (f 80) checkNot80_299 (n - 2) (by omega)
