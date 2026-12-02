import OMAStatements.S_mo_180411

open OMA.S_mo_180411
open Set Metric

theorem OMA.solution : type_of% @OMA.S_mo_180411.main := by
  intro n hn
  refine ⟨isCompact_closedBall _ _, ?_⟩
  intro B hB hs h0 he
  obtain ⟨x, hx, hout⟩ := he _ (isCompact_closedBall 0 1)
  have hc := isPreconnected_connectedComponentIn (F := Bᶜ) (x := (0 : E n))
  obtain ⟨y, hy, heq⟩ := hc.intermediate_value (mem_connectedComponentIn h0) hx
    continuous_norm.continuousOn (a := 0) (show (1 : ℝ) ∈ _ from
      ⟨by simp, (show 1 < ‖x‖ by simpa using hout).le⟩)
  exact (connectedComponentIn_subset Bᶜ 0 hy) (hs (by simpa using heq))
