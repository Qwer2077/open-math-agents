-- Credit: @Qwer2077
import OMAReductions.R_oeis_a223088_R1

open OMA.S_oeis_a223088

private def checkNot82 : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, cur => decide (cur ≠ 82) && checkNot82 k (f cur)

private lemma checkNot82_sound : ∀ k cur, checkNot82 k cur = true → ∀ j < k, f^[j] cur ≠ 82
  | 0, _, _, _, hj => by omega
  | k + 1, cur, h, 0, _ => by
    simp only [checkNot82, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  | k + 1, cur, h, j + 1, hj => by
    simp only [checkNot82, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Function.iterate_succ_apply]
    exact checkNot82_sound k (f cur) h.2 j (by omega)

private theorem checkNot82_299 : checkNot82 299 (f 82) = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a223088_R1.H1 := by
  intro n hle hge
  have h1 : a 1 = 82 := rfl
  rw [h1]
  unfold a
  have heq : n - 1 = (n - 2) + 1 := by omega
  rw [heq, Function.iterate_succ_apply]
  exact checkNot82_sound 299 (f 82) checkNot82_299 (n - 2) (by omega)
