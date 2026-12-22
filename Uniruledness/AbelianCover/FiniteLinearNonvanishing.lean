import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Set.Finite.Basic

/-!
# Simultaneous nonvanishing for finitely many linear maps
-/

namespace Uniruledness.AbelianCover

noncomputable section

universe u v w

variable {K : Type u} [Field K] [Infinite K]
    {W : Type v} [AddCommGroup W] [Module K W]
    {I : Type w} {V : I → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

/-- A finite family of nonzero linear maps over an infinite field has
a common vector on which all maps have nonzero values. -/
theorem exists_finite_linear_nonvanishing (s : Finset I) (f : ∀ i, W →ₗ[K] V i)
    (hf : ∀ i ∈ s, f i ≠ 0) : ∃ t : W, ∀ i ∈ s, f i t ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert j s hj ih =>
    obtain ⟨a,ha⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hJ := hf j (Finset.mem_insert_self j s)
    obtain ⟨b,hb⟩ : ∃ b : W, f j b ≠ 0 := by
      by_contra! h
      apply hJ
      ext t
      exact h t
    let T (i : I) : Set K := {r | f i (a+r • b) = 0}
    have hT (i : I) (hi : i ∈ insert j s) : (T i).Finite := by
      have hEither : f i a ≠ 0 ∨ f i b ≠ 0 := by
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact Or.inr hb
        · exact Or.inl (ha i hi)
      by_cases hz : f i b = 0
      · have hn := hEither.resolve_right (not_not_intro hz)
        apply Set.finite_empty.subset
        intro r hr
        change f i (a+r • b) = 0 at hr
        rw [map_add,map_smul,hz,smul_zero,add_zero] at hr
        exact (hn hr).elim
      · apply Set.Subsingleton.finite
        intro r hr t ht
        change f i (a+r • b) = 0 at hr
        change f i (a+t • b) = 0 at ht
        rw [map_add,map_smul] at hr ht
        have he : r • f i b = t • f i b := add_left_cancel (hr.trans ht.symm)
        have hZero : (r-t) • f i b = 0 := by rw [sub_smul,he,sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hZero).resolve_right hz)
    have hFinite : (⋃ i ∈ (↑(insert j s) : Set I), T i).Finite :=
      (insert j s).finite_toSet.biUnion hT
    obtain ⟨r,hr⟩ := hFinite.exists_notMem
    exact ⟨a+r • b,fun i hi h => hr (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,h⟩⟩)⟩

end

end Uniruledness.AbelianCover
