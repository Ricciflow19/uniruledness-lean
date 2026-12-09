import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Complete a finite independent family with vectors from a given basis
-/

namespace Uniruledness.AbelianCover

/-- A partial independent family on a subset of the index set of a basis extends
to a basis on the original index set, using vectors from the given basis in the
remaining positions. -/
theorem exists_basis_completion {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι] (b : Module.Basis ι K V) (J : Set ι) (v : J → V)
    (hv : LinearIndependent K v) :
    ∃ d : Module.Basis ι K V,
      (∀ j : J, d j.val = v j) ∧ (∀ i ∉ J, ∃ j : ι, d i = b j) := by
  classical
  let w : J ⊕ ι → V := Sum.elim v b
  let I := Set.range (Sum.inl : J → J ⊕ ι)
  have hI : LinearIndepOn K w I :=
    (linearIndepOn_range_iff Sum.inl_injective w).mpr hv
  obtain ⟨T, _, hIT, hTspan, hT⟩ := exists_linearIndepOn_extension hI (Set.subset_univ I)
  have hspan : (⊤ : Submodule K V) ≤ Submodule.span K (Set.range (fun t : T => w t.val)) := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hi : w (Sum.inr i) ∈ Submodule.span K (w '' T) :=
      hTspan ⟨_, Set.mem_univ _, rfl⟩
    rw [Set.image_eq_range] at hi
    exact hi
  let q : Module.Basis T K V := Module.Basis.mk hT.linearIndependent_restrict hspan
  let f : J ↪ T :=
    ⟨fun j => ⟨Sum.inl j, hIT (Set.mem_range_self j)⟩,
      fun _ _ e => Sum.inl_injective (congrArg Subtype.val e)⟩
  let a : J ≃ Set.range f := Equiv.ofInjective f f.injective
  have hJ := Fintype.card_congr (Equiv.Set.sumCompl J)
  have hF := Fintype.card_congr (Equiv.Set.sumCompl (Set.range f))
  have hA := Fintype.card_congr a
  have hB : Fintype.card T = Fintype.card ι :=
    Fintype.card_congr (q.indexEquiv b)
  rw [Fintype.card_sum] at hJ hF
  let c : ↥Jᶜ ≃ ↥((Set.range f)ᶜ) := Fintype.equivOfCardEq (by omega)
  let e : ι ≃ T := (Equiv.Set.sumCompl J).symm.trans
    ((Equiv.sumCongr a c).trans (Equiv.Set.sumCompl (Set.range f)))
  have hAct (j : J) : e j.val = f j := by
    simp [e, a, Equiv.Set.sumCompl_symm_apply_of_mem j.property]
  have hInactive (i : ι) (hi : i ∉ J) : e i ∉ Set.range f := by
    have h : e i = (c ⟨i, hi⟩).val := by
      simp [e, Equiv.Set.sumCompl_symm_apply_of_notMem hi]
    exact h.symm ▸ (c ⟨i, hi⟩).property
  refine ⟨q.reindex e.symm, ?_, ?_⟩
  · intro j
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, hAct]
    change (Module.Basis.mk hT.linearIndependent_restrict hspan) (f j) = v j
    rw [Module.Basis.mk_apply]
  · intro i hi
    rcases hCase : (e i).val with j | j
    · exfalso
      exact hInactive i hi ⟨j, Subtype.ext hCase.symm⟩
    · refine ⟨j, ?_⟩
      rw [Module.Basis.reindex_apply, Equiv.symm_symm]
      change (Module.Basis.mk hT.linearIndependent_restrict hspan) (e i) = b j
      rw [Module.Basis.mk_apply, hCase]

end Uniruledness.AbelianCover
