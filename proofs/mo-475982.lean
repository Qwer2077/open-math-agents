import OMAStatements.S_mo_475982

open OMA.S_mo_475982
theorem OMA.solution : type_of% @OMA.S_mo_475982.main := fun X _ x r hr =>
  ⟨fun h => ⟨(2 * r - Metric.diam (Metric.ball x r)) / 4, by linarith, fun y z hy hyr hz hzr => by
    have := Metric.dist_le_diam_of_mem Metric.isBounded_ball (Metric.mem_ball'.2 hyr) (Metric.mem_ball'.2 hzr)
    dsimp [gromovProduct] at *
    linarith⟩, fun ⟨ε, hε, ha⟩ => by
  have : Metric.diam (Metric.ball x r) ≤ 2 * r - min ε r :=
    Metric.diam_le_of_forall_dist_le (by linarith [min_le_right ε r]) fun y hy z hz => by
      have hyr := Metric.mem_ball'.1 hy
      have hzr := Metric.mem_ball'.1 hz
      by_contra! h
      have := dist_triangle_left y z x
      have := min_le_left ε r
      have product := ha y z (by linarith) hyr (by linarith) hzr
      unfold gromovProduct at product
      linarith
  linarith [lt_min hε hr]⟩
