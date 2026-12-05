-- Credit: @Qwer2077
import OMAReductions.R_InvariantSubspaceProblem_Invariant_subspace_problem_R3

/-! Proof of `InvariantSubspaceProblem.Invariant_subspace_problem.R3.H1`: a nonzero commuting
operator that is non-injective or non-dense-range yields a nontrivial closed invariant subspace
via its kernel or the closure of its range. -/

open InvariantSubspaceProblem

theorem OMA.solution : OMA.R_InvariantSubspaceProblem_Invariant_subspace_problem_R3.H1 := by
  intro H _ _ T S hS hcomm hcase
  rcases hcase with hninj | hndense
  · refine ⟨{
      toSubspace := LinearMap.ker S.toLinearMap
      ne_bot := fun hbot => hninj (LinearMap.ker_eq_bot.mp hbot)
      ne_top := fun htop => hS <| ContinuousLinearMap.ext fun x => by
        have hx : x ∈ LinearMap.ker S.toLinearMap := htop ▸ Submodule.mem_top
        exact LinearMap.mem_ker.mp hx
      is_closed := by
        have hset : (LinearMap.ker S.toLinearMap : Set H) = S ⁻¹' {0} := by
          ext x; simp [LinearMap.mem_ker]
        rw [hset]
        exact isClosed_singleton.preimage S.continuous
      is_fixed := by
        rintro _ ⟨x, hx, rfl⟩
        have hsx : S x = 0 := hx
        show S (T x) = 0
        rw [hcomm x, hsx, map_zero]
    }⟩
  · refine ⟨{
      toSubspace := (LinearMap.range S.toLinearMap).topologicalClosure
      ne_bot := fun hbot => hS <| ContinuousLinearMap.ext fun x => by
        have hx : S x ∈ (LinearMap.range S.toLinearMap).topologicalClosure :=
          Submodule.le_topologicalClosure _ ⟨x, rfl⟩
        rw [hbot, Submodule.mem_bot] at hx
        exact hx
      ne_top := fun htop => hndense fun x => by
        have hx : x ∈ (LinearMap.range S.toLinearMap).topologicalClosure := htop ▸ Submodule.mem_top
        have hcoe : ((LinearMap.range S.toLinearMap).topologicalClosure : Set H) =
            closure (Set.range S) := rfl
        exact hcoe ▸ hx
      is_closed := Submodule.isClosed_topologicalClosure _
      is_fixed := by
        rintro _ ⟨y, hy, rfl⟩
        have hcoe : ((LinearMap.range S.toLinearMap).topologicalClosure : Set H) =
            closure (Set.range S) := rfl
        change T y ∈ ((LinearMap.range S.toLinearMap).topologicalClosure : Set H)
        rw [hcoe] at hy ⊢
        have hsub : T '' closure (Set.range S) ⊆ closure (Set.range S) :=
          (image_closure_subset_closure_image T.continuous).trans <|
            closure_mono fun z hz => by
              rcases hz with ⟨_, ⟨x, rfl⟩, rfl⟩
              exact ⟨T x, hcomm x⟩
        exact hsub ⟨y, hy, rfl⟩
    }⟩
