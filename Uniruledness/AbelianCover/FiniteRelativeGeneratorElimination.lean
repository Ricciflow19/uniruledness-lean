import Uniruledness.AbelianCover.SurjectiveSurgeryGeneratorTransfer
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.QuotientGroup.Defs

/-! A finite collection of relative generators can be eliminated one
at a time, even if surgery kills a different lift of the same class. -/

namespace Uniruledness.AbelianCover

open Function Set

variable {A B F : Type*} [Group B] [Group F]

/-- A selected generator is dispensable when its image belongs to the
image of the incoming subgroup. -/
theorem map_sup_closure_image_eq_top_of_maps_into_subgroup [Group A]
    (j : A →* B) (hj : Surjective j) (G : Subgroup A) {a : A}
    (ha : j a ∈ G.map j) {S : Set A} (hGen : G ⊔ Subgroup.closure (insert a S) = ⊤) :
    G.map j ⊔ Subgroup.closure (j '' S) = ⊤ := by
  have h : (G ⊔ Subgroup.closure (insert a S)).map j = ⊤ :=
    hGen ▸ Subgroup.map_top_of_surjective j hj
  rw [Subgroup.map_sup, MonoidHom.map_closure, image_insert_eq,
    insert_eq, Subgroup.closure_union, ← sup_assoc] at h
  have hle : Subgroup.closure ({j a} : Set B) ≤ G.map j := by
    rw [Subgroup.closure_le]
    exact singleton_subset_iff.mpr ha
  rwa [sup_eq_left.mpr hle] at h

/-- If a surjection kills a lift of a relative class, it sends every
representative of that class into the new incoming range. -/
theorem maps_into_incoming_range_of_killed_relative_lift [CommGroup A]
    (f : F →* A) (g : F →* B) (j : A →* B) (hComm : j.comp f = g)
    {a z : A} (hKill : j z = 1)
    (hRel : QuotientAddGroup.mk' f.toAdditive.range (Additive.ofMul z) =
      QuotientAddGroup.mk' f.toAdditive.range (Additive.ofMul a)) : j a ∈ g.range := by
  obtain ⟨b, hb, he⟩ := (QuotientAddGroup.mk'_eq_mk' f.toAdditive.range).mp hRel
  obtain ⟨c, hc⟩ := hb
  change Additive.ofMul (f (Additive.toMul c)) = b at hc
  have heAdd : Additive.ofMul z + Additive.ofMul (f (Additive.toMul c)) = Additive.ofMul a := by
    rw [hc]
    exact he
  have he' : z * f (Additive.toMul c) = a := congrArg Additive.toMul heAdd
  refine ⟨Additive.toMul c, ?_⟩
  rw [← he', map_mul, hKill, one_mul]
  exact (DFunLike.congr_fun hComm (Additive.toMul c)).symm

/-- A finite generating set can be reduced one element at a time
through surjective maps compatible with an incoming group. The
terminal incoming map is surjective. -/
theorem exists_surjective_incoming_after_finitely_many_reductions
    {State : Type*} (G : State → Type*) [∀ s, Group (G s)]
    (f : ∀ s, F →* G s) (Step : State → State → Prop)
    (hStep : ∀ (s : State) (a : G s), ∃ (t : State) (j : G s →* G t),
      Step s t ∧ Surjective j ∧ j.comp (f s) = f t ∧ j a ∈ (f t).range)
    (s₀ : State) [Group.FG (G s₀)] :
    ∃ t, Relation.ReflTransGen Step s₀ t ∧ Surjective (f t) := by
  classical
  have reduce (s : State) (S : Finset (G s))
      (hS : (f s).range ⊔ Subgroup.closure (S : Set (G s)) = ⊤) :
      ∃ t, Relation.ReflTransGen Step s t ∧ Surjective (f t) := by
    generalize hN : S.card = N
    induction N using Nat.strong_induction_on generalizing s with
    | ind N ih =>
      by_cases hSome : S.Nonempty
      · obtain ⟨a, ha⟩ := hSome
        obtain ⟨t, j, hst, hj, hComm, hja⟩ := hStep s a
        have hMap : (f s).range.map j = (f t).range := by rw [← MonoidHom.range_comp, hComm]
        have hIns : insert a (↑(S.erase a) : Set (G s)) = ↑S := by
          rw [← Finset.coe_insert, Finset.insert_erase ha]
        have hGen : (f s).range ⊔ Subgroup.closure (insert a (↑(S.erase a) : Set (G s))) = ⊤ :=
          hIns.symm ▸ hS
        have h' := map_sup_closure_image_eq_top_of_maps_into_subgroup j hj (f s).range (hMap.symm ▸ hja) hGen
        rw [hMap, ← Finset.coe_image] at h'
        have hLt : ((S.erase a).image j).card < N :=
          Finset.card_image_le.trans_lt ((Finset.card_erase_lt_of_mem ha).trans_le hN.le)
        obtain ⟨u, htu, hu⟩ := ih _ hLt t _ h' rfl
        exact ⟨u, htu.head hst, hu⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hSome, Finset.coe_empty, Subgroup.closure_empty, sup_bot_eq] at hS
        exact ⟨s, .refl, MonoidHom.range_eq_top.mp hS⟩
  obtain ⟨S, hS, hFinite⟩ := Group.fg_iff.mp (inferInstance : Group.FG (G s₀))
  refine reduce s₀ hFinite.toFinset ?_
  rw [hFinite.coe_toFinset, hS, sup_top_eq]

end Uniruledness.AbelianCover
