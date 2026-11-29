import OMAReductions.R_oeis_a289760_R1

/-! Modulo 13, the sum of four sixth powers cannot be 5. -/

private def residues : Finset (ZMod 13) := {0, 1, -1}

private theorem sixthPowerMem : ∀ x : ZMod 13, x ^ 6 ∈ residues := by
  decide +kernel

private theorem noSum : ∀ w ∈ residues, ∀ x ∈ residues, ∀ y ∈ residues, ∀ z ∈ residues,
    w + x + y + z ≠ (5 : ZMod 13) := by
  decide +kernel

open OMA.S_oeis_a289760 in
theorem OMA.solution : OMA.R_oeis_a289760_R1.H1 := by
  change Nat.Prime 13 ∧ HasMissingResidue 13
  refine ⟨by decide, 5, ?_⟩
  rintro ⟨w, x, y, z, heq⟩
  exact noSum _ (sixthPowerMem w) _ (sixthPowerMem x) _ (sixthPowerMem y) _ (sixthPowerMem z) heq
