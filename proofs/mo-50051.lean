import OMAStatements.S_mo_50051

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_50051.main := by
  intro A B DA DB hA hB da db hi center seam θ par
  rw [integral2_divergence_prod_of_hasFDerivAt A B DA DB 0 0 1 1
      hA.continuousOn hB.continuousOn (fun p _ => da p) (fun p _ => db p) hi,
    intervalIntegral.integral_congr (μ := volume) seam,
    intervalIntegral.integral_congr (μ := volume) center]
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => par t ht)
    ((hA.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
  simpa using congrArg ((↑) : ℝ → Real.Angle) ht.symm
