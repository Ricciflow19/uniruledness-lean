import Mathlib.Topology.Homotopy.Basic

/-! Two nested strong deformation retractions compose,
keeping the smallest subspace fixed throughout. -/

namespace Uniruledness.AbelianCover

open Function Set ContinuousMap

noncomputable section

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Compose strong deformation retractions given as relative
homotopies to the maps through their included images. -/
theorem homotopicRel_comp_strong_deformation_retractions
    (j : C(Y, X)) (hj : Injective j) (i : C(Z, Y)) (r : C(X, Y)) (s : C(Y, Z))
    (h₁ : (ContinuousMap.id X).HomotopicRel (j.comp r) (range j))
    (h₂ : (ContinuousMap.id Y).HomotopicRel (i.comp s) (range i)) :
    (ContinuousMap.id X).HomotopicRel ((j.comp i).comp (s.comp r)) (range (j.comp i)) := by
  obtain ⟨H₁⟩ := h₁
  obtain ⟨H₂⟩ := h₂
  have hR (x : Z) : r (j (i x)) = i x := hj (H₁.fst_eq_snd (mem_range_self (i x))).symm
  let F₁ : (ContinuousMap.id X).HomotopyRel (j.comp r) (range (j.comp i)) :=
    { toHomotopy := H₁.toHomotopy
      prop' := fun t x hx => H₁.eq_fst t
        (show x ∈ range j by obtain ⟨z, rfl⟩ := hx; exact mem_range_self (i z)) }
  let F₂ : (j.comp r).HomotopyRel ((j.comp i).comp (s.comp r)) (range (j.comp i)) :=
    { toHomotopy := (Homotopy.refl j).comp (H₂.toHomotopy.comp (Homotopy.refl r))
      prop' := by
        rintro t _ ⟨z, rfl⟩
        change j (H₂ (t, r (j (i z)))) = j (r (j (i z)))
        rw [hR z, H₂.eq_fst t (mem_range_self z)]
        rfl }
  exact ⟨F₁.trans F₂⟩

end

end Uniruledness.AbelianCover
