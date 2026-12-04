import OMAStatements.S_mo_180692
open OMA.S_mo_180692

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180692.main) := by
  rintro ⟨b,hb⟩
  obtain ⟨r, hr⟩ := exists_lt (min b 0)
  obtain ⟨u,v,⟨hg,hs⟩,he⟩ := hb r (hr.trans_le (min_le_left _ _)) (lp.single 2 (0 : K) (1 : ℂ))
  have hr₀ := hr.trans_le (min_le_right b 0)
  have eq (k : K) : ((symbol k : ℂ) - r) * u k = (Pi.single (M := fun _ : K => ℂ) 0 1) k := by
    have h := congrArg (fun z : H => z k) he
    change v k - (r : ℂ) * u k = _ at h
    rw [hg] at h
    simpa [sub_mul,lp.single_apply] using h
  have off (k : K) (hk : k ≠ 0) : u k = 0 := by
    have h := eq k
    rw [Pi.single_eq_of_ne hk] at h
    apply (mul_eq_zero.mp h).resolve_left
    have hn : 0 ≤ symbol k := by unfold symbol; positivity
    exact_mod_cast (sub_pos.mpr (hr₀.trans_le hn)).ne'
  have hz : u (0 : K) = 0 := (hasSum_single (0 : K) off).unique hs
  have h := eq 0
  simp [hz] at h
