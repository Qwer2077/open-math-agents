import OMAReductions.R_oeis_a289740_R1

/-! Modulo 31, the sum of three sixth powers cannot be 15. -/

private def residues : Finset (ZMod 31) := {0, 1, 2, 4, 8, 16}

private theorem sixthPowerMem : ∀ x : ZMod 31, x ^ 6 ∈ residues := by
  decide +kernel

private theorem noSum : ∀ x ∈ residues, ∀ y ∈ residues, ∀ z ∈ residues,
    x + y + z ≠ (15 : ZMod 31) := by
  decide +kernel

open OMA.S_oeis_a289740 in
theorem OMA.solution : OMA.R_oeis_a289740_R1.H1 := by
  change Nat.Prime 31 ∧ HasMissingResidue 31
  refine ⟨by decide, 15, ?_⟩
  rintro ⟨x, y, z, heq⟩
  exact noSum _ (sixthPowerMem x) _ (sixthPowerMem y) _ (sixthPowerMem z) heq
