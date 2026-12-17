import Mathlib.Algebra.Group.Subgroup.Ker

/-! If a surjective map kills the additional generators, the remaining
subgroup generates the quotient. The retained space can be identified
with the original group by an isomorphism before this calculation. -/

namespace Uniruledness.AbelianCover

open Function Set

variable {A B C F : Type*} [Group A] [Group B] [Group C] [Group F]

/-- A surjection with a specified set of kernel generators maps the
complementary generating subgroup onto the target. -/
theorem map_eq_top_of_sup_closure_and_kills (j : A →* B) (hj : Surjective j)
    (G : Subgroup A) (S : Set A) (hGen : G ⊔ Subgroup.closure S = ⊤)
    (hKill : ∀ s ∈ S, j s = 1) :
    G.map j = ⊤ := by
  have hK : (Subgroup.closure S).map j = ⊥ := by
    apply le_antisymm _ bot_le
    rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    intro s hs
    exact Subgroup.mem_bot.mpr (hKill s hs)
  have hTop : (G ⊔ Subgroup.closure S).map j = ⊤ := hGen ▸ Subgroup.map_top_of_surjective j hj
  rwa [Subgroup.map_sup, hK, sup_bot_eq] at hTop

/-- If the retained group maps isomorphically to the original one and
surjectively to the new one, killing all lifts of the additional
original generators leaves a surjection from the incoming group. -/
theorem surjective_comp_of_killed_lift_generators
    (i : A →* B) (hi : Bijective i) (j : A →* C) (hj : Surjective j) (f : F →* A)
    (S : Set B) (hGen : (i.comp f).range ⊔ Subgroup.closure S = ⊤)
    (hKill : ∀ s ∈ S, ∃ k, i k = s ∧ j k = 1) :
    Surjective (j.comp f) := by
  let e := MulEquiv.ofBijective i hi
  let q : B →* C := j.comp e.symm.toMonoidHom
  have hq : Surjective q := hj.comp e.symm.surjective
  have hKill' (s : B) (hs : s ∈ S) : q s = 1 := by
    obtain ⟨k, hk, hk'⟩ := hKill s hs
    change j (e.symm s) = 1
    rw [← hk]
    change j (e.symm (e k)) = 1
    rw [e.symm_apply_apply, hk']
  have h := map_eq_top_of_sup_closure_and_kills q hq (i.comp f).range S hGen hKill'
  have hQ : q.comp i = j := by
    ext x
    exact congrArg j (e.symm_apply_apply x)
  have hEq : ((i.comp f).range).map q = (j.comp f).range := by
    rw [← MonoidHom.range_comp, ← MonoidHom.comp_assoc, hQ]
  rw [hEq] at h
  exact MonoidHom.range_eq_top.mp h

/-- A surjective homomorphism that kills one generator maps the
remaining generators to a generating set together with the image
of the original subgroup. -/
theorem map_sup_closure_image_eq_top_of_kills_one
    (j : A →* B) (hj : Surjective j) (G : Subgroup A) {s : A}
    (hKill : j s = 1) {S : Set A} (hGen : G ⊔ Subgroup.closure (insert s S) = ⊤) :
    G.map j ⊔ Subgroup.closure (j '' S) = ⊤ := by
  have h : (G ⊔ Subgroup.closure (insert s S)).map j = ⊤ :=
    hGen ▸ Subgroup.map_top_of_surjective j hj
  rwa [Subgroup.map_sup, MonoidHom.map_closure, image_insert_eq, hKill, Subgroup.closure_insert_one] at h

end Uniruledness.AbelianCover
