import OMAStatements.S_mo_344268

open OMA.S_mo_344268

theorem OMA.solution : type_of% @OMA.S_mo_344268.main := by
  intro z₁ z₂ z hz1 hz2 _ _ _ hz
  set c := max (‖1 - z₁‖ / (1 - ‖z₁‖)) (‖1 - z₂‖ / (1 - ‖z₂‖))
  have hc0 : 0 ≤ c := le_max_of_le_left (div_nonneg (norm_nonneg _) (by linarith))
  have hS : Convex ℝ {w : ℂ | ‖1 - w‖ + c * ‖w‖ ≤ c} := by
    have convex := (convexOn_univ_dist (1 : ℂ)).add (ConvexOn.smul hc0 convexOn_univ_norm)
    simpa only [Set.sep_univ, Pi.add_apply, smul_eq_mul, dist_eq_norm, norm_sub_rev] using
      convex.convex_le c
  have k (w : ℂ) (hw : ‖w‖ < 1) (h : ‖1 - w‖ / (1 - ‖w‖) ≤ c) : ‖1 - w‖ + c * ‖w‖ ≤ c := by
    rw [div_le_iff₀ (by linarith)] at h
    nlinarith
  have hz' : ‖1 - z‖ + c * ‖z‖ ≤ c := convexHull_min (by
    rintro w (rfl | rfl | rfl)
    exacts [k _ hz1 (le_max_left _ _), k _ hz2 (le_max_right _ _), by simp]) hS hz
  rcases lt_or_ge ‖z‖ 1 with h | h
  · rw [div_le_iff₀ (by linarith)]
    nlinarith
  · have : ‖1 - z‖ = 0 := by nlinarith [norm_nonneg (1 - z), mul_nonneg hc0 (sub_nonneg.2 h)]
    rw [← sub_eq_zero.1 (norm_eq_zero.1 this)]
    simpa using hc0
